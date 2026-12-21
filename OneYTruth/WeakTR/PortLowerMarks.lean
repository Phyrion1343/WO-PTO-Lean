import OneYTruth.WeakTR.PortSiblingWords

/-! Each sibling receives its own strictly smaller root mark. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


def LowerMarks (l g x m v z : Obj A) :=
  ∃ k i t j, lookup g (pair k i) v ∧ lookup l i (pair t j) ∧
    ((i ≠ x ∧ z = pair t j) ∨ (i = x ∧ ∃ b, mem b m ∧ z = pair t b))

def SiblingData (l g x m e w : Obj A) :=
  Total w e ∧ ∀ i z, lookup w i z → LowerMarks l g x m i z

def SiblingEdges (p g h q : Obj A) := Encodes (Sibling p g h) q

theorem lowerMarks_def (l₀ : Shown B Γ p) (g₀ : Shown B Γ q) (x₀ : Shown B Γ l) (m₀ : Shown B Γ α) (v₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => LowerMarks (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair (h2.comp ((m3.trans m4).ground B))) (v₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
      (Defined.and (Defined.arithmetic s ((l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (h2.comp ((m3.trans m4).ground B)) ((h3.comp (m4.ground B)).pair h4)))
      (Defined.or (Defined.and ((Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))).neg
          (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h3.comp (m4.ground B)).pair h4))))
        (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
          (by
            refine exObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (Defined.and (Defined.arithmetic s (h5.mem (m₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B))))
              (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h3.comp ((m4.trans m5).ground B)).pair h5))))))))))

theorem siblingData_def (l₀ : Shown B Γ p) (g₀ : Shown B Γ q) (x₀ : Shown B Γ l) (m₀ : Shown B Γ α) (e₀ : Shown B Γ β) (w₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => SiblingData (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (total_def s w₀ e₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((w₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (lowerMarks_def s (l₀.comp ((m1.trans m2).ground B)) (g₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (m₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2))))

theorem siblingEdges_def (p₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (q₀ : Shown B Γ α) :
    Defined B Γ (fun τ => SiblingEdges (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (q₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (sibling_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)))))


variable (r₀ : AddressMap x d a b g e h) (marks : SiblingData l₀ g x m e l₁)
include r₀ marks

omit [Nonempty R] in
theorem SiblingData.label (p : Image h k i v) (q : lookup l₁ v z) :
    ∃ t j, lookup l₀ i (pair t j) ∧
      ((i ≠ x ∧ z = pair t j) ∨ (i = x ∧ ∃ b, mem b m ∧ z = pair t b)) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := marks.2 _ _ q
  obtain rfl := r₀.origin_eq s p (r₀.origin s a)
  exact ⟨_,_,b,c⟩

omit [Nonempty R] in
theorem SiblingData.at_tile (p : Image h k i v) (q : Single (lookup l₀))
    (l : lookup l₀ i (pair t j)) :
    (i ≠ x ∧ lookup l₁ v (pair t j)) ∨
      (i = x ∧ ∃ b, mem b m ∧ lookup l₁ v (pair t b)) := by
  obtain ⟨_,y⟩ := (marks.1.2 _ (r₀.bound s p)).exists
  obtain ⟨_,_,b,c⟩ := marks.label s r₀ p y
  obtain ⟨rfl,rfl⟩ := pair_split (q l b)
  rcases c with ⟨h,rfl⟩|⟨h,b,g,rfl⟩
  · exact .inl ⟨h,y⟩
  exact .inr ⟨h,_,g,y⟩

#print axioms SiblingData.at_tile
#print axioms siblingEdges_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
