import OneYTruth.BareGap.Private

/-! Move public and private formulas through allocations at the top band. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

def Charged (w : T.State) : Mode 0 r (Dot (r+1) m) → Prop
  | .outer => True
  | .localAt i a => Armed w i (a 0) w.b

abbrev Shift (T : Kit D r m) (w u : T.State) (f : Dot (r+1) m → Dot (r+1) m) :=
  Flow w u f (.top (cap D+1))

theorem Shift.trans (h : T.Shift w u f) (e : T.Shift u z g) :
    T.Shift w z (g ∘ f) := h.thenTop e

theorem Shift.charged (h : T.Shift w u f) (md : M.present w w.b) (c : Charged w M) :
    Charged u (M.map f) := by
  cases M with
  | outer => trivial
  | localAt i a => exact (h.armed (l:=i) (a:=a 0) (md.1 0).1 trivial).mpr c
variable [WellFoundedLT (Dot (r+1) m)]
theorem Shift.at' (e : T.Shift w u f) (md : M.present w w.b) (ok : Ready w w.b v)
    (a : T.At w d M v p) : T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [e.toEmbed.label md ok]
  exact all e a (Nat.le_succ _)

theorem Shift.mode (e : T.Shift w u f) (md : M.present w w.b) :
    (M.map f).present u u.b := by
  cases M with
  | outer => trivial
  | localAt _ t =>
    exact ⟨fun j => ⟨e.ord _ (md.1 j).1 (md.1 j).2,
      u.below _ (World.ordinal (e.ord _ (md.1 j).1 (md.1 j).2)).mem⟩,
      (e.ordered md.1).mpr md.2⟩

theorem Shift.name (e : T.Shift w u f) {s : Kind} {x}
    (a : Live w w.b s (K:=0) (r:=r) (m:=3) x) : Live u u.b s (next f s x) :=
  e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) a

structure Lose (T : Kit D r m) (w : T.State) (n : ℕ) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

theorem Lose.lower {k : ℕ} (a : T.Lose w n) (l : k ≤ n) : T.Lose w k :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem Lose.step (l : T.Lose w (n+1)) (ok : Ready w w.b v)
    (md : M.present w w.b) (power : Charged w M) (d) (p : F 0 r 3) (call : Callable d p) (sz : p.shape.depth ≤ D) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u d (M.map f) (Store.map f v) p ∨
        (if d then T.Demand u (M.map f) (Store.map f v) p
         else T.At u true (M.map f) (Store.map f v) p)) := by
  by_contra no
  apply l.loss
  apply create l.pay (Nat.le_succ _) d (label M v p) (by rwa [label_level])
    (fun _ _ _ a => physical a ok md p)
  · intro u f e
    rw [← e.toEmbed.label md ok]
    have g := Shift.charged e md power
    cases p with
    | imp | all =>
      refine ⟨?_,fun _ => trivial⟩
      cases M <;> exact g
    | atom b =>
      cases d with
      | true => exact False.elim call
      | false =>
        refine ⟨?_,by simp⟩
        cases b with
        | bot | mem => trivial
        | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial
  · intro u f h pay
    rw [← h.toEmbed.label md ok]
    have a : T.Shift w u f := h
    cases d
    · intro t
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr t⟩
    cases p with
    | atom => exact False.elim call
    | imp =>
      intro x y
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y⟩⟩
    | all =>
      intro x y z
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y,z⟩⟩
  intro u f h pay t
  rw [← h.toEmbed.label md ok] at t
  by_contra loss
  exact no ⟨u,f,h,⟨pay,loss⟩,.inl t⟩

end Kit

end OmegaY.PTO.Gap.Comp.Plane
