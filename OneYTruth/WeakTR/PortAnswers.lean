import OneYTruth.WeakTR.PortPrograms

/-! The two kinds of answer use the old template or the entire saved forest, including its marks. -/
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


/-- Syntactic guards. The saved state must have the locked root of the indicated
length. In particular a random member of the ambient set of good states cannot
act as an answer. -/
def Saves (b x : Obj A) :=
  ∃ d p f l w, x = Diagram d p f l ∧ Frame d p f l ∧ lookup f (zero A) w ∧
    Locked b w ∧ (∀ i, mem i d → RootAt p i → i = zero A) ∧
    ∀ i, mem i d → i ≠ zero A → ∃ x, Link f (tag₁ A) i x

def SourceWordA (t b d r i w z : Obj A) :=
  (i = zero A ∧ Sealed t d r b z) ∨ (i ≠ zero A ∧ StarMask t b w z ∧ ∃ a, Word (zero A) a w ∧ Word (zero A) a z)

def MakeA (t b d r x y : Obj A) :=
  ∃ n p f g l, x = Diagram n p f l ∧ y = Diagram n p g l ∧ Template d n p g l ∧
    ∀ i w z, lookup f i w → lookup g i z → SourceWordA t b d r i w z

def MakeB (t d r e x y : Obj A) :=
  ∃ n p f g l h, x = Diagram n p f l ∧ y = Diagram n p g l ∧ Template e n p f l ∧
    Template d n p g l ∧ Sealed t d r e h ∧ IsFinite h ∧
    ∀ i w z, lookup f i w → lookup g i z → Substitute e w h z

def IsTemplate (d x : Obj A) :=
  ∃ n p f l, x = Diagram n p f l ∧ Template d n p f l

theorem saves_def (b₀ : Shown B Γ p) (x₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Saves (p τ) (q τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h3.comp ((m4.trans m5).ground B)).pair (h4.comp (m5.ground B)))))))
      (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
      (Defined.and (Defined.arithmetic s ((h3.comp ((m4.trans m5).ground B)).entry (Expr.const _ (zero A)) h5))
      (Defined.and (locked_low s (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) h5)
      (Defined.and (by
        refine allObj s ?_
        intro X6 C6 π6 m6 v6 h6
        exact (Defined.imp (Defined.arithmetic s (h6.mem (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B))))
          (Defined.imp (rootAt_def s (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) h6)
          (Defined.arithmetic s (h6.eq (Expr.const _ (zero A)))))))
      (by
        refine allObj s ?_
        intro X7 C7 π7 m7 v7 h7
        exact (Defined.imp (Defined.arithmetic s (h7.mem (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m7)))).ground B))))
          (Defined.imp ((Defined.arithmetic s (h7.eq (Expr.const _ (zero A))))).neg
          (by
            refine exObj s ?_
            intro X8 C8 π8 m8 v8 h8
            exact (link_def s (h3.comp ((m4.trans (m5.trans (m7.trans m8))).ground B)) (Expr.const _ (tag₁ A)) (h7.comp (m8.ground B)) h8)))))))))))

theorem sourceWordA_def (t₀ : Shown B Γ p) (b₀ : Shown B Γ q) (d₀ : Shown B Γ l) (r₀ : Shown B Γ α) (i₀ : Shown B Γ β) (w₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => SourceWordA (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (i₀.eq (Expr.const _ (zero A))))
      (sealed_low s t₀ d₀ r₀ b₀ z₀))
    (Defined.and ((Defined.arithmetic s (i₀.eq (Expr.const _ (zero A))))).neg
      (Defined.and (starMask_def s t₀ b₀ w₀ z₀)
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.and (word_low s (Expr.const _ (zero A)) h1 (w₀.comp (m1.ground B)))
          (word_low s (Expr.const _ (zero A)) h1 (z₀.comp (m1.ground B))))))))

theorem makeA_def (t₀ : Shown B Γ p) (b₀ : Shown B Γ q) (d₀ : Shown B Γ l) (r₀ : Shown B Γ α) (x₀ : Shown B Γ β) (y₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => MakeA (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h3.comp ((m4.trans m5).ground B)).pair h5)))))
      (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h4.comp (m5.ground B)).pair h5)))))
      (Defined.and (template_def s (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h4.comp (m5.ground B)) h5)
      (by
        refine allObj s ?_
        intro X6 C6 π6 m6 v6 h6
        refine allObj s ?_
        intro X7 C7 π7 m7 v7 h7
        refine allObj s ?_
        intro X8 C8 π8 m8 v8 h8
        exact (Defined.imp (Defined.arithmetic s ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans m8)))).ground B)).entry (h6.comp ((m7.trans m8).ground B)) (h7.comp (m8.ground B))))
          (Defined.imp (Defined.arithmetic s ((h4.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)).entry (h6.comp ((m7.trans m8).ground B)) h8))
          (sourceWordA_def s (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)) (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)) (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)) (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)) (h6.comp ((m7.trans m8).ground B)) (h7.comp (m8.ground B)) h8))))))))

theorem makeB_def (t₀ : Shown B Γ p) (d₀ : Shown B Γ q) (r₀ : Shown B Γ l) (e₀ : Shown B Γ α) (x₀ : Shown B Γ β) (y₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => MakeB (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).pair ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair (h5.comp (m6.ground B)))))))
      (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).pair ((h4.comp ((m5.trans m6).ground B)).pair (h5.comp (m6.ground B)))))))
      (Defined.and (template_def s (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h5.comp (m6.ground B)))
      (Defined.and (template_def s (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h4.comp ((m5.trans m6).ground B)) (h5.comp (m6.ground B)))
      (Defined.and (sealed_low s (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (d₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) h6)
      (Defined.and (Defined.arithmetic s (h6.fin))
      (by
        refine allObj s ?_
        intro X7 C7 π7 m7 v7 h7
        refine allObj s ?_
        intro X8 C8 π8 m8 v8 h8
        refine allObj s ?_
        intro X9 C9 π9 m9 v9 h9
        exact (Defined.imp (Defined.arithmetic s ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9))))).ground B)).entry (h7.comp ((m8.trans m9).ground B)) (h8.comp (m9.ground B))))
          (Defined.imp (Defined.arithmetic s ((h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans m9)))).ground B)).entry (h7.comp ((m8.trans m9).ground B)) h9))
          (substitute_def s (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9)))))))).ground B)) (h8.comp (m9.ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) h9)))))))))))

theorem isTemplate_def (d₀ : Shown B Γ p) (x₀ : Shown B Γ q) :
    Defined B Γ (fun τ => IsTemplate (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (template_def s (d₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)))

#print axioms isTemplate_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
