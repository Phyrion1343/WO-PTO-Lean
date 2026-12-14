import OneYTruth.Gap.AuxTheory

/-!
The common core of the compiler. A state has a payment for a bounded
number of further allocations above the induction band. Installing a
closure invokes two subprograms, each in its own copy of the context.
The first is a contract, to be met in *every* possible relocated body
environment. The second is the program after the installation.
-/
namespace OmegaY.PTO.Gap.Comp
open Aux Function
variable {K r m : ℕ} {R O W : Type}

abbrev Vals (R O : Type) := Val ℕ R O

abbrev Arg (R O : Type) : Kind → Type
  | .num => ℕ
  | .set => R
  | .ord => O

def get (v : Vals R O) : (s : Kind) → ℕ → Arg R O s
  | .num => v.num
  | .set => v.real
  | .ord => v.ord

def put (v : Vals R O) : (s : Kind) → ℕ → Arg R O s → Vals R O
  | .num, i, a => {v with num := update v.num i a}
  | .set, i, a => {v with real := update v.real i a}
  | .ord, i, a => {v with ord := update v.ord i a}

structure Ren (R O : Type) where
  real : R → R
  ord : O → O

namespace Ren
def act (f : Ren R O) (v : Vals R O) : Vals R O :=
  ⟨v.num,f.real ∘ v.real,f.ord ∘ v.ord⟩

theorem subst (f : Ren R O) (v : Vals R O) (σ : Names) :
    f.act (v.subst σ) = (f.act v).subst σ := rfl
end Ren

theorem sub_put (v : Vals R O) (σ : Env) (s : Kind) (x y : ℕ) :
    v.subst (Env.read (Env.put σ s x y)) =
      put (v.subst (Env.read σ)) s x (get v s y) := by
  rw [Env.read_put]
  cases s <;> simp only [Val.subst,Val.write,put,get,comp_update]

theorem get_put (v : Vals R O) (s : Kind) (y : ℕ) (a : Arg R O s) :
    get (put v s y a) s y = a := by
  cases s <;> simp only [get,put] <;> exact update_self _ _ _

theorem freeze {σ : Env} {s : Kind} {y : ℕ} (h : Env.avoids σ s y)
    (v : Vals R O) (a : Arg R O s) :
    (put v s y a).subst (Env.read σ) = v.subst (Env.read σ) := by
  cases s <;> simp [put,Val.subst,Env.read,funext_iff,comp_apply] <;>
    intro x <;> exact update_of_ne (h x) _ _

def pull (B : Frame K r m ℕ R O) (v : Vals R O) : Named K r m where
  eqN i j := B.eqN (v.num i) (v.num j)
  test t i j := B.test t (v.num i) (v.num j)
  mem i j := B.mem (v.num i) (v.real j)
  eqO i j := B.eqO (v.ord i) (v.ord j)
  lt i j := B.lt (v.ord i) (v.ord j)
  rel i u a := B.rel i (v.ord ∘ u) (v.arg a)

theorem pull_atom (B : Frame K r m ℕ R O) (v : Vals R O) (a : Atom K r m)
    (σ : Names) : (pull B v).atom σ a ↔ B.atom (v.subst σ) a := by
  cases a <;> rfl

structure Data (K r m : ℕ) (R O W : Type) where
  win : W → Prop
  pay : ℕ → W → Prop
  ok : W → Vals R O → Prop
  name : W → (s : Kind) → Arg R O s → Prop
  has : W → Bool → Vals R O → F K r m → Prop

namespace Data
variable (D : Data K r m R O W)

/-- Only ordinary formulae are called by the tableau interpreter. The
nonlogical types, including one-step unfolding, are handled separately. -/
def demand (w : W) (d : Bool) (v : Vals R O) (p : F K r m) : Prop :=
  match d,p with
  | false, _ => D.has w true v p
  | true, .imp a b => D.has w true v a ∧ D.has w false v b
  | true, .all s i a => ∃ z, D.name w s z ∧ D.has w false (put v s i z) a
  | true, .atom _ => False

structure Push (w u : W) (f : Ren R O) : Prop where
  ok : ∀ {v}, D.ok w v → D.ok u (f.act v)
  has : ∀ {v d p}, D.ok w v → D.has w d v p → D.has u d (f.act v) p

/-- A bounded family of subprograms implementing an axiom. -/
def supplies (p : F K r m) := ∃ n, ∀ w v,
    D.pay n w → D.ok w v → D.has w false v p → D.win w

def contradiction (Γ : Context K r m) := ∃ n, ∀ w v,
    D.pay n w → D.ok w v →
    (∀ c ∈ Γ, D.has w c.sign (v.subst (Env.read c.env)) c.form) → D.win w

end Data

def Callable : Bool → F K r m → Prop
  | true,.atom _ => False
  | _,_ => True

structure Rules (D : Data K r m R O W) : Prop where
  lower : ∀ {i j w}, i ≤ j → D.pay j w → D.pay i w
  sub : ∀ {w v}, D.ok w v → ∀ σ, D.ok w (v.subst σ)
  read : ∀ {w v}, D.ok w v → ∀ s i, D.name w s (get v s i)
  write : ∀ {w v s a}, D.ok w v → D.name w s a → ∀ i, D.ok w (put v s i a)
  atoms : ∀ {w}, D.pay 0 w → ¬D.win w → ∃ B : Frame K r m ℕ R O,
    ∀ d v a, D.ok w v → D.has w d v (.atom a) → Claim.Signed d (B.atom v a)
  invoke : ∀ {w v d p}, D.ok w v → D.has w d v p → D.demand w d v p → D.win w
  alloc : ∀ {w v n} (d) (p : F K r m), Callable d p → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → D.pay n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → D.pay n u → D.has u d (f.act v) p → D.win u) →
    D.win w

namespace Data
variable {D : Data K r m R O W} {Γ : Context K r m}
  {v : Vals R O} {w u : W} {f : Ren R O}

def EnvOK (D : Data K r m R O W) (w : W) (v : Vals R O) (Γ : Context K r m) :=
  ∀ c ∈ Γ, D.has w c.sign (v.subst (Env.read c.env)) c.form

theorem EnvOK.add (a : D.EnvOK w v Γ) {d : Bool} {σ : Env} {p : F K r m}
    (l : D.has w d (v.subst (Env.read σ)) p) :
    D.EnvOK w v (⟨d,σ,p⟩ :: Γ) := by
  intro c e
  rcases List.mem_cons.mp e with rfl|e
  · exact l
  exact a _ e

theorem EnvOK.push (a : D.EnvOK w v Γ) (h : Rules D) (ok : D.ok w v)
    (m : D.Push w u f) : D.EnvOK u (f.act v) Γ :=
  fun c l => m.has (h.sub ok _) (a c l)

theorem EnvOK.freeze (a : D.EnvOK w v Γ) {s : Kind} {y : ℕ} (h : Fresh s y Γ)
    (z : Arg R O s) : D.EnvOK w (put v s y z) Γ := by
  intro c e
  rw [Comp.freeze (h _ e)]
  exact a _ e

theorem tableau {T : Theory K r m} (h : Rules D)
    (supply : ∀ p ∈ T, D.supplies p) (d : Refute T Γ) : D.contradiction Γ := by
  unfold contradiction
  induction d with
  | @close Γ no =>
    refine ⟨0,?_⟩
    intro w v energy ok inputs
    by_contra l
    obtain ⟨B,hB⟩ := h.atoms energy l
    apply no
    refine ⟨pull B v,Val.ident,?_⟩
    intro d σ a e
    rw [Val.id_subst,pull_atom B v a]
    exact hB _ _ _ (h.sub ok _) (inputs _ e)
  | @cut Γ σ p _ _ left right =>
    obtain ⟨n,l⟩ := left
    obtain ⟨m,r⟩ := right
    refine ⟨max n m+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial energy (h.sub ok (Env.read σ))
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _) cost) (a.ok ok)
        ((inputs.push h ok a).add val)
    · exact fun _ _ a cost val => r _ _ (h.lower (le_max_right _ _) cost) (a.ok ok)
        ((inputs.push h ok a).add val)
  | @use Γ p σ ax _ rest =>
    obtain ⟨n,l⟩ := rest
    obtain ⟨m,r⟩ := supply p ax
    refine ⟨max n m+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial energy (h.sub ok (Env.read σ))
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _) cost) (a.ok ok)
        ((inputs.push h ok a).add val)
    · exact fun _ _ a cost val => r _ _ (h.lower (le_max_right _ _) cost)
        (a.ok (h.sub ok _)) val
  | @arrow Γ σ p q e _ _ left right =>
    obtain ⟨n,l⟩ := left
    obtain ⟨m,r⟩ := right
    refine ⟨max n m+2,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial energy (h.sub ok (Env.read σ))
    · intro u f a cost val
      have ok' := a.ok (h.sub ok (Env.read σ))
      apply h.alloc false q trivial cost ok'
      · exact fun _ _ b next vq => r _ _ (h.lower (le_max_right _ _) next) (b.ok (a.ok ok))
          (((inputs.push h ok a).push h (a.ok ok) b).add vq)
      · intro _ _ b _ k
        exact h.invoke (b.ok ok') (b.has ok' (a.has (h.sub ok _) (inputs _ e)))
          ⟨b.has ok' val,k⟩
    · exact fun _ _ a cost val => l _ _ (h.lower (le_max_left _ _ |>.trans (Nat.le_succ _)) cost)
        (a.ok ok) ((inputs.push h ok a).add val)
  | @deny Γ σ p q e _ rest =>
    obtain ⟨n,l⟩ := rest
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc true (.imp p q) trivial energy (h.sub ok (Env.read σ))
    · intro u f a cost val
      exact l _ _ cost (a.ok ok) (((inputs.push h ok a).add val.2).add val.1)
    · exact fun _ _ a _ val => h.invoke (a.ok (h.sub ok _))
        (a.has (h.sub ok _) (inputs _ e)) val
  | @inst Γ σ s x p y e _ rest =>
    obtain ⟨n,l⟩ := rest
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc false p trivial energy (h.sub ok (Env.read (Env.put σ s x y)))
    · exact fun _ _ a cost val => l _ _ cost (a.ok ok) ((inputs.push h ok a).add val)
    · intro u f a _ val
      have av := a.ok ok
      rw [Ren.subst,sub_put] at val
      exact h.invoke (a.ok (h.sub ok _)) (a.has (h.sub ok _) (inputs _ e))
        ⟨_,h.read av s y,val⟩
  | @witness Γ σ s x p y e fresh _ rest =>
    obtain ⟨n,l⟩ := rest
    refine ⟨n+1,?_⟩
    intro w v energy ok inputs
    change D.EnvOK w v Γ at inputs
    apply h.alloc true (.all s x p) trivial energy (h.sub ok (Env.read σ))
    · rintro u f a cost ⟨z,name,val⟩
      apply l _ _ cost (h.write (a.ok ok) name y)
      apply ((inputs.push h ok a).freeze fresh z).add
      rw [sub_put,Comp.freeze (fresh _ e),get_put]
      exact val
    · exact fun _ _ a _ val => h.invoke (a.ok (h.sub ok _))
        (a.has (h.sub ok _) (inputs _ e)) val

end Data

end OmegaY.PTO.Gap.Comp
