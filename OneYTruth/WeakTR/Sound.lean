import OneYTruth.WeakTR.Normal

/-! Soundness of finite refutations also for arbitrary Henkin domains. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Semantic
variable {N R O : Type} {B : Structure N R O} {v : Val N R O}
  {T : Theory 0 1 1} {Γ : Context 0 1 1}

def symbols (B : Structure N R O) (v : Val N R O) : Diagram where
  eqN i j := B.eqN (v.num i) (v.num j)
  test t i j := B.test t (v.num i) (v.num j)
  mem i j := B.mem (v.num i) (v.real j)
  eqO i j := B.eqO (v.ord i) (v.ord j)
  lt i j := B.lt (v.ord i) (v.ord j)
  rel i u a := B.rel i (v.ord ∘ u) (v.arg a)

theorem atoms (B : Structure N R O) (v : Val N R O) (w : Names)
    (a : Atom 0 1 1) : (symbols B v).atom w a ↔ B.atom (v.subst w) a := by cases a <;> rfl

def Obj (N R O : Type) : Kind → Type
  | .num => N
  | .set => R
  | .ord => O

def set (v : Val N R O) : ∀ s : Kind, ℕ → Obj N R O s → Val N R O
  | .num,x,y => {v with num := update v.num x y}
  | .set,x,y => {v with real := update v.real x y}
  | .ord,x,y => {v with ord := update v.ord x y}

def get (v : Val N R O) : ∀ s : Kind, ℕ → Obj N R O s
  | .num => v.num
  | .set => v.real
  | .ord => v.ord

theorem freeze {σ : OmegaY.PTO.Gap.Aux.Env} {s : Kind} {y : ℕ} (h : Env.avoids σ s y)
    (v : Val N R O) (z : Obj N R O s) :
    (set v s y z).subst (Env.read σ) = v.subst (Env.read σ) := by
  cases s <;> simp [set,Val.subst,Env.read,funext_iff,comp_apply] <;>
    exact fun i => update_of_ne (h i) _ _

theorem replace (v : Val N R O) (σ : Names) (s : Kind) (x y : ℕ) :
    v.subst (σ.write s x y) = set (v.subst σ) s x (get v s y) := by
  cases s <;> simp [set,get,Val.subst,Val.write,comp_update]

theorem self (v : Val N R O) (s : Kind) (y : ℕ) (z : Obj N R O s) :
    get (set v s y z) s y = z := by cases s <;> exact update_self _ _ _

theorem all (B : Structure N R O) (v : Val N R O) (s : Kind) (x : ℕ) (p : Form) :
    B.holds v (.all s x p) ↔ ∀ z, B.holds (set v s x z) p := by cases s <;> rfl

open Claim
def Realizes (B : Structure N R O) (v : Val N R O) (Γ : Context 0 1 1) :=
  ∀ c ∈ Γ, Signed c.sign (B.holds (v.subst (Env.read c.env)) c.form)

theorem Realizes.add (h : Realizes B v Γ) {d : Bool} {σ : OmegaY.PTO.Gap.Aux.Env} {p : Form}
    (w : Signed d (B.holds (v.subst (Env.read σ)) p)) :
    Realizes B v (⟨d,σ,p⟩ :: Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact w
  · exact h _ e

theorem Realizes.change (h : Realizes B v Γ)
    {s : Kind} {y : ℕ} (l : Fresh s y Γ) (z : Obj N R O s) : Realizes B (set v s y z) Γ := by
  intro c m
  rw [freeze (l _ m)]
  exact h _ m

theorem sound (d : Refute T Γ) (B : Structure N R O) (m : Satisfies B T)
    (v : Val N R O) : ¬Realizes B v Γ := by
  induction d generalizing v with
  | close h =>
    intro a
    refine h ⟨symbols B v,Val.ident,fun _ _ _ e => ?_⟩
    rw [atoms]
    exact a _ e
  | cut σ p _ _ l r =>
    intro a
    by_cases h : B.holds (v.subst (Env.read σ)) p
    · exact l v (a.add (pos.mpr h))
    · exact r v (a.add (neg.mpr h))
  | use σ p _ ih => exact fun a => ih v (a.add (pos.mpr (m _ p _)))
  | arrow h _ _ l r =>
    intro a
    exact l v (a.add (neg.mpr (fun u => r v (a.add (pos.mpr (pos.mp (a _ h) u))))))
  | deny h _ ih =>
    intro a
    obtain ⟨w,e⟩ := Classical.not_imp.mp (neg.mp (a _ h))
    exact ih v ((a.add (neg.mpr e)).add (pos.mpr w))
  | inst y h _ ih =>
    intro a
    apply ih v
    apply a.add
    rw [pos,Env.read_put,replace]
    exact (all _ _ _ _ _).mp (pos.mp (a _ h)) _
  | witness y h f _ ih =>
    intro a
    have no := neg.mp (a _ h)
    apply no
    apply (all _ _ _ _ _).mpr
    intro z
    by_contra l
    apply ih (set v _ y z)
    apply (a.change f z).add
    rw [neg,Env.read_put,replace,freeze (f _ h),self]
    exact l


end Semantic

theorem Model.induct {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
    {c : Bool} {P : Presentation} {B : Structure N R O} (s : Model c B)
    (p : proves c P) : Induct B.sets (B.test (indexOf P.index)) := by
  let v : Val N R O :=
    ⟨fun _ => Classical.arbitrary N,fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  by_contra h
  apply Semantic.sound p B s.sat v
  intro t u
  obtain rfl := List.mem_singleton.mp u
  exact Claim.neg.mpr (mt (B.challenge s.eq _ P).mp h)

#print axioms Model.induct

end OneY.WeakTR.Source
