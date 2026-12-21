import OneYTruth.WeakTR.StaticSeam

/-! A single local discount suffices when only one sender can reach the payment ceiling. The output may still demand several different prices from that sender. -/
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

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

/-- The preimage or the seam and the price cap for its left leg. -/
def Discount (J : Class₂ A) (C P₀ : Obj A → Obj A) (c u x y j i : Obj A) :=
  (mem y u ∧ J x y ∧ Through j (C (pair x y))) ∨
  (∃ h l, J h l ∧ Retains c u P₀ x h ∧ Retains c u P₀ y l ∧ Through j (C (pair h l))) ∨
  (J x u ∧ (x = c → Through j i) ∧ (x ≠ c →
      Through j (C (pair x u)) ∧ mem (C (pair x u)) (C (pair c u))) ∧
    (Retains c u P₀ y c ∨ ∃ l, J c l ∧ Retains c u P₀ y l ∧ Through j (C (pair c l))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Discount.apply (k : mem i (C (pair c u))) (m : Discount J C P₀ c u x y j i) :
    Recover J C P₀ (replaceOne C c u i) c u x y j := by
  rcases m with a|b|⟨w,f,l,p⟩
  · exact .inl a
  · exact .inr (.inl b)
  right; right
  refine ⟨w,?_,?_,p⟩
  · by_cases e : x = c
    · subst x; simp only [replaceOne]; exact f rfl
    rw [replaceOne,if_neg (show pair x u ≠ pair c u from fun r => e (pair_split r).1)]
    exact (l e).1
  by_cases e : x = c
  · subst x; simp only [replaceOne]; exact k
  rw [replaceOne,if_neg (show pair x u ≠ pair c u from fun r => e (pair_split r).1)]
  exact (l e).2

omit [Nonempty N] [Nonempty R] in
theorem discounted (n : N) (u₀ : u = num A (A.raw.S n))
    (a : Quotes e J C) (b : Quotes f K R₀) (p : Shape u J) (q : Shape v₀ K)
    (pay : J c u) (r : Shift c u v₀ P₀) (m : MapDef C)
    (t : IsOrd D₀) (z : ∀ d, mem (C d) D₀) (k : mem i (C (pair c u)))
    (l : ∀ x y, K x y → Discount J C P₀ c u x y (R₀ (pair x y)) i) :
    Insert D₀ e f u v₀ := by
  have h := (replacement s m (.inl k)).1
  refine ⟨n,J,K,C,R₀,P₀,_,c,u₀,a,b,p,q,pay,r,h,?_,fun _ _ w => (l _ _ w).apply k⟩
  intro y
  unfold replaceOne
  split
  · exact t.1 _ (z _) _ k
  exact z y

#print axioms discounted
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
