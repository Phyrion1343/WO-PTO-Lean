import OneYTruth.WeakTR.EdgeFormula

/-! One simultaneous reflection step for an arbitrary encoded table. The point bound obtained in the reply is strictly smaller than the cut. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

abbrev Rels (s : Source.Model true B) (A : Numbers B) := (language s A).archive

def OK (s : Source.Model true B) (y i w d f r e t g : Obj A) :=
  Fits (Rels s A) ((language s A).incoming y) i w d f r e t g

theorem reflect (o : IsOrd y) (m : mem w y) (v : (language s A).edge i x y)
    (h : OK s y i w d f r e t g)
    (b : Param x d) (c : Param x f) (l : Param x r) (n : Param x e) (u : Param x t) :
    ∃ z a, mem z x ∧ OK s x i z d f r e t a := by
  have k : Param x (code d f r e t) :=
    (b.pairing c).pairing (l.pairing (n.pairing u))
  have j : (language s A).requests y i (code d f r e t) :=
    ⟨w,m,(run _ _ i w d f r e t).mpr ⟨g,h⟩⟩
  obtain ⟨z,p,q⟩ := (language s A).reflect s o v k j
  obtain ⟨a,r⟩ := (run _ _ i z d f r e t).mp q
  exact ⟨z,a,p,r⟩

theorem initial (o : IsOrd b) (m : ℕ) :
    ∃ f : ℕ → Obj A, mem b (f 0) ∧ (∀ i, i ≤ m → IsOrd (f i)) ∧
      (∀ i j, i < j → j ≤ m → mem (f i) (f j)) ∧
      ∀ i j k, i < j → j < k → k ≤ m → ∀ q, mem q (f i) ∨ q = f i →
        (language s A).edge q (f j) (f k) := by
  obtain ⟨f,d,K,h,l⟩ := (language s A).ray s b o m
  exact ⟨f,l,h.ord,h.inc,fun _ _ _ u v w _ r => h.full s u v w r⟩

theorem weaken (o : IsOrd y) (v : (language s A).edge i x y) (l : mem j i ∨ j = i) :
    (language s A).edge j x y := by
  rcases l with l|rfl
  · exact (((language s A).edge_eq s o i x).mp v).2.2.1 _ l
  exact v

#print axioms reflect
#print axioms initial
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
