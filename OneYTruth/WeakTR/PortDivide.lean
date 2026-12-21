import OneYTruth.WeakTR.PortSplit

/-! The branch count a is the number of additional siblings, so zero means one copy. -/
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


def Branch (d p f l x m a y : Obj A) :=
  ∃ b g e h q w v, y = Diagram e q w v ∧ Packed x d a b g e h ∧
    SiblingEdges p g h q ∧ SiblingWords f g h e w ∧ SiblingData l g x m e v

def Divide (d p f l x m a y : Obj A) :=
  Exposed d p l x m ∧ Branch d p f l x m a y

theorem branch_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (x₀ : Shown B Γ β) (m₀ : Shown B Γ γ) (a₀ : Shown B Γ δ) (y₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Branch (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    refine exObj s ?_
    intro X7 C7 π7 m7 v7 h7
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)).eq ((h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).pair ((h5.comp ((m6.trans m7).ground B)).pair ((h6.comp (m7.ground B)).pair h7)))))
      (Defined.and (packed_low s (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)))
      (Defined.and (siblingEdges_def s (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h5.comp ((m6.trans m7).ground B)))
      (Defined.and (siblingWords_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h6.comp (m7.ground B)))
      (siblingData_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (m₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) h7))))))

theorem divide_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (x₀ : Shown B Γ β) (m₀ : Shown B Γ γ) (a₀ : Shown B Γ δ) (y₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Divide (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.and (exposed_def s d₀ p₀ l₀ x₀ m₀)
    (branch_def s d₀ p₀ f₀ l₀ x₀ m₀ a₀ y₀))


theorem Divide.sound (o : Frame d p₀ f l₀) (v : MarkedBy d l₀ c)
    (p : Divide d p₀ f l₀ x m a y) :
    ∃ e p' f' l', y = Diagram e p' f' l' ∧ Frame e p' f' l' ∧ MarkedBy e l' c := by
  obtain ⟨r,_,_,_,_,_,_,_,rfl,b,u,w,l⟩ := p
  have h := (packed_iff s).mp b
  exact ⟨_,_,_,_,rfl,sibling_frame s o r h w l u,sibling_marks o r h l v⟩

#print axioms Divide.sound
#print axioms divide_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
