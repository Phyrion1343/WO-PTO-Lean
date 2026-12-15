import OneYTruth.BareGap.Invert

/-! Compare an atomic guarded formula with its private call, including the failed guard. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
variable {i j : Fin r} {s : Kind} {x : ℕ}
variable [WellFoundedLT (Dot (r+1) m)]
def hereKey (v : Store 0 r 3 (Dot (r+1) m)) : Aux.Keys 0 (Dot (r+1) m) := v.ord ∘ keys 0

def localMode (i : Fin r) (v : Store 0 r 3 (Dot (r+1) m)) : Mode 0 r (Dot (r+1) m) :=
  .localAt i (hereKey v)

def Tests (T : Kit D r m) (i : Fin r) (p : F 0 r 3) (n : ℕ) : Prop :=
  ∀ {w v d}, T.Lose w n → Ready w w.b v → Monotone (hereKey v) → Armed w i (hereKey v 0) w.b →
    T.At w d (localMode i v) v p →
    T.At w (!d) .outer v (p.guarded i (keys 0)) → False


theorem Lose.atomic (l : T.Lose w n) {a : Atom 0 r 3}
    (h : evalAtom M v a = evalAtom .outer v a)
    (x : T.At w d M v (.atom a)) (y : T.At w (!d) .outer v (.atom a)) : False := by
  have z : T.At w d .outer v (.atom a) := by
    unfold At at x ⊢
    rwa [label,h] at x
  apply l.loss
  cases d
  · exact clash y z
  exact clash z y

def Allowed (v : Store 0 r 3 (Dot (r+1) m)) (a : Aux.Keys 0 ℕ) :=
    Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (hereKey v)

theorem callAllowed (a : Aux.Keys 0 ℕ) :
    (localMode i v).ok i (v.ord ∘ a) ↔ Allowed v a := by
  simp [Mode.ok,Allowed,localMode]

theorem sameCall {a : Aux.Keys 0 ℕ} (b : Vars 3) (h : Allowed v a) :
    evalAtom (localMode i v) v (.call i a b) = evalAtom .outer v (.call i a b) := by
  rw [evalAtom,evalAtom,if_pos ((callAllowed a).mpr h),if_pos ⟨h.1,trivial⟩]

theorem Lose.self (l : T.Lose w n) {a : Aux.Keys 0 ℕ} {b : Vars 3}
    (x : T.At w true (localMode i v) v (.atom (.call i a b))) : Allowed v a := by
  by_contra e
  unfold At at x
  rw [label,evalAtom,if_neg (mt (callAllowed a).mp e)] at x
  exact l.loss x.finish

theorem same_symbol (i : Fin r) (a : Aux.Keys 0 ℕ) (b : Vars 3) :
    T.Tests i (.atom (.call i a b)) 5 := by
  intro w v d l ok mono _ x y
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

theorem atom_tests (i : Fin r) (a : Atom 0 r 3)
    (e : Continuations.earlierSymbols i (F.atom a).shape) :
    T.Tests i (.atom a) 5 := by
  cases a with
  | call j a b =>
    rcases (show j ≤ i from e).lt_or_eq with lt|rfl
    · intro w v d l _ _ _ x y
      rw [F.guarded,if_neg lt.ne] at y
      exact l.atomic (by simp [evalAtom,localMode,Mode.ok,lt]) x y
    exact same_symbol _ _ _
  | _ =>
    intro w v d l _ _ _ x y
    exact l.atomic rfl x y


end Kit

end OmegaY.PTO.Gap.Comp.Plane
