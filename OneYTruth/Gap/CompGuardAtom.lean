import OneYTruth.Gap.CompConnect

/-! Public history tests and private constant lookup agree on every
atom, including a use of the current symbol at an illegal key. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

def hereKey (v : Store K r m X) : Keys K X := v.ord ∘ keys K

def localMode (i : Fin r) (v : Store K r m X) : Mode K r X :=
  .localAt i (hereKey v)

def Tests (T : Setup K r m D X) (i : Fin r) (p : F K r m) (n : ℕ) : Prop :=
  ∀ {w v d}, T.Lose w n → Ready w w.b v → Monotone (hereKey v) →
    T.At w d (localMode i v) v p →
    T.At w (!d) .outer v (p.guarded i (keys K)) → False


theorem Lose.atomic (l : T.Lose w n) {a : Atom K r m}
    (h : evalAtom M v a = evalAtom .outer v a)
    (x : T.At w d M v (.atom a)) (y : T.At w (!d) .outer v (.atom a)) : False := by
  have z : T.At w d .outer v (.atom a) := by
    unfold At at x ⊢
    rwa [label,h] at x
  apply l.loss
  cases d
  · exact clash (.inl rfl) y z
  exact clash (.inl rfl) z y

def Allowed (v : Store K r m X) (a : Keys K ℕ) :=
    Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (hereKey v)

theorem callAllowed (a : Keys K ℕ) :
    (localMode i v).ok i (v.ord ∘ a) ↔ Allowed v a := by
  simp [Mode.ok,Allowed,localMode]

theorem sameCall {a : Keys K ℕ} (b : Vars m) (h : Allowed v a) :
    evalAtom (localMode i v) v (.call i a b) = evalAtom .outer v (.call i a b) := by
  rw [evalAtom,evalAtom,if_pos ((callAllowed a).mpr h),if_pos ⟨h.1,trivial⟩]

theorem Lose.self (l : T.Lose w n) {a : Keys K ℕ} {b : Vars m}
    (x : T.At w true (localMode i v) v (.atom (.call i a b))) : Allowed v a := by
  by_contra e
  unfold At at x
  rw [label,evalAtom,if_neg (mt (callAllowed a).mp e)] at x
  exact l.loss x.finish

theorem same_symbol (i : Fin r) (a : Keys K ℕ) (b : Vars m) :
    T.Tests i (.atom (.call i a b)) 5 := by
  intro w v d l ok mono x y
  rw [F.guarded,if_pos rfl] at y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  cases d
  · obtain ⟨u,f,e,k,h,j⟩ := (l.lower (show 4 ≤ 5 by decide)).posPair ok y
    have hx : T.At u false (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
    exact k.atomic (sameCall b (Claim.pos.mp (k.past h))) hx j
  obtain ⟨u,f,e,k,h|j⟩ := l.negPair ok y
  · have hx : T.At u true (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
    exact Claim.neg.mp (k.past h) (k.self hx)
  have hx : T.At u true (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
  exact k.atomic (sameCall b (k.self hx)) hx j

theorem atom_tests (i : Fin r) (a : Atom K r m)
    (e : Continuations.earlierSymbols i (F.atom a).shape) :
    T.Tests i (.atom a) 5 := by
  cases a with
  | call j a b =>
    rcases (show j ≤ i from e).lt_or_eq with lt|rfl
    · intro w v d l _ _ x y
      rw [F.guarded,if_neg lt.ne] at y
      exact l.atomic (by simp [evalAtom,localMode,Mode.ok,lt]) x y
    exact same_symbol _ _ _
  | _ =>
    intro w v d l _ _ x y
    exact l.atomic rfl x y

#print axioms atom_tests
end OmegaY.PTO.Gap.Comp.Setup
