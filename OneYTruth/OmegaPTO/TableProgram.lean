import OneYTruth.OmegaPTO.TableCopies

/-!
# A single simulation for all stages of the original positive graph

No choices of separate starting tables are made for finite prefixes.
The choice of the next controls, including the queue discipline, is
arbitrary. The step assumption is one-sided, so a positive subgraph
of the full closure is also covered.
-/
namespace OmegaY.PTO

open Keys Table

structure Positive (K : Nat) where
  n : Nat
  R : Nat → Key K Nat → Nat → Nat → Prop

namespace Positive

variable {K r i j c u x y : Nat} {q t : Key K Nat} {s : Scene K r}
  {a b : Word K} {d e : Positive K}

/-- Consequences of the original one-step reflection rule. Downward
closure is permitted at all new points, including old pairs. -/
inductive Consequence (d : Positive K) (c u i : Nat) (q : Key K Nat) :
    Nat → Key K Nat → Nat → Nat → Prop
  | keep {j x y : Nat} {t : Key K Nat} : d.R j t x y →
      Consequence d c u i q j (mapKey (old c u) t) (old c u x) (old c u y)
  | copy {j x y : Nat} {t : Key K Nat} : d.R j t x y → y < u → Consequence d c u i q j t x y
  | endpoint {j x : Nat} {t : Key K Nat} : d.R j t x u → Earlier j t i q →
      Consequence d c u i q j t x (old c u c)
  | weaken {j x y : Nat} {t v : Key K Nat} : Consequence d c u i q j t x y → Fits v x → v ≤ t →
      Consequence d c u i q j v x y

structure Step (d e : Positive K) (c u i : Nat) (q : Key K Nat) : Prop where
  req : d.R i q c u
  width : e.n = d.n+(u-c)
  facts : ∀ {j t x y}, e.R j t x y → Consequence d c u i q j t x y

structure Sim (d : Positive K) (s : Scene K r) : Prop where
  ready : s.Ready
  width : d.n = s.n
  hold : ∀ {i q x y}, d.R i q x y → s.R i q x y

theorem Sim.advance (h : d.Sim s) (step : Step d e c u i q)
    (pay : s.Two c u i q a b) : e.Sim (s.next pay.cu i q a b) := by
  refine ⟨pay.next_ready,?_,?_⟩
  · rw [step.width,h.width]; rfl
  · intro j t x y v
    have hv := step.facts v
    clear v
    induction hv with
    | keep e => exact pay.old_fact (h.hold e)
    | copy e l => exact pay.inside_fact (h.hold e) l
    | endpoint e l => exact pay.endpoint (h.hold e) l
    | weaken _ f l ih => exact Scene.weaken pay.next_ready ih f l

theorem Sim.can_advance (h : d.Sim s) (step : Step d e c u i q) :
    ∃ a b, ∃ pay : s.Two c u i q a b, e.Sim (s.next pay.cu i q a b) := by
  obtain ⟨a,b,pay⟩ := Scene.pays h.ready (h.hold step.req)
  exact ⟨a,b,pay,h.advance step pay⟩

structure Program (K r : Nat) where
  graph : Nat → Positive K
  cut : Nat → Nat
  target : Nat → Nat
  layer : Nat → Nat
  control : Nat → Key K Nat
  init : (graph 0).n = 2
  start : ∀ {i t x y}, (graph 0).R i t x y → i < r ∧ Fits t x ∧ x = 0 ∧ y = 1
  step : ∀ m, Step (graph m) (graph (m+1)) (cut m) (target m) (layer m) (control m)

namespace Program

variable (p : Program K r)

theorem starts : (p.graph 0).Sim (Scene.start K r) := by
  refine ⟨Scene.start_ready _ _,p.init,?_⟩
  intro j t x y v
  obtain ⟨jr,f,rfl,rfl⟩ := p.start v
  exact Scene.weaken (Scene.start_ready _ _) (Scene.start_all _ _ j jr) f (le_high _)

structure Play (p : Program K r) where
  scene : Nat → Scene K r
  start : scene 0 = Scene.start K r
  sim : ∀ m, (p.graph m).Sim (scene m)
  payment : ∀ m, ∃ a b,
    ∃ pay : (scene m).Two (p.cut m) (p.target m) (p.layer m) (p.control m) a b,
    scene (m+1) = (scene m).next pay.cu (p.layer m) (p.control m) a b

/-- A history is built by dependent recursion on the stage, one simulation
for the entire original program. -/
theorem plays : Nonempty p.Play := by
  classical
  let State := fun m => {s : Scene K r // (p.graph m).Sim s}
  have advance (m : Nat) (s : State m) :
      ∃ t : State (m+1), ∃ a b,
        ∃ pay : s.val.Two (p.cut m) (p.target m) (p.layer m) (p.control m) a b,
        t.val = s.val.next pay.cu (p.layer m) (p.control m) a b := by
    obtain ⟨a,b,pay,h⟩ := s.property.can_advance (p.step m)
    exact ⟨⟨_,h⟩,a,b,pay,rfl⟩
  let history : ∀ m, State m := Nat.rec (motive:=State) ⟨_,p.starts⟩
    (fun m s => (advance m s).choose)
  exact ⟨fun m => (history m).val,rfl,fun m => (history m).property,
    fun m => (advance m (history m)).choose_spec⟩

theorem bounds (m : Nat) : p.cut m < p.target m ∧ p.target m < (p.graph m).n := by
  obtain ⟨s⟩ := p.plays
  have e := (s.sim m).hold (p.step m).req
  rw [(s.sim m).width]
  exact ⟨e.2.2.1,e.2.2.2.1⟩

end Program
end Positive
end OmegaY.PTO
#print axioms OmegaY.PTO.Positive.Program.plays

