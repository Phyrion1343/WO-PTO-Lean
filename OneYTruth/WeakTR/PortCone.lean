import OneYTruth.WeakTR.PortSumNext

/-! The cone consists of ordinary nodes only. Its boundary test does not count packets. -/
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


def Cone (f l c x i : Obj A) := Ordinary l i ∧ Trace (Link f c) i x
def Interior (f l c x i : Obj A) := Cone f l c x i ∧ i ≠ x

def Tight (f l c x i : Obj A) :=
  Kind l i (normal A) ∧ (i ≠ x → ∀ w j z, lookup f i w → AtPos w j z → Le c j →
    ∃ y, z = Addr y ∧ Cone f l c x y)

def HeatOK (f l c x : Obj A) :=
  (∀ i, Cone f l c x i → Tight f l c x i) ∧
  ∀ i j y, Ordinary l i → Le c j → Link f j i y → Cone f l c x y → Cone f l c x i

def Firing (d p f l u x c : Obj A) :=
  Bare d p l u ∧ Belongs (lookup p) l u x ∧ HeightAt f x c ∧ HeatOK f l c x

theorem cone_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (x₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Cone (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (ordinary_def s l₀ i₀)
    (trace_link_def s f₀ c₀ i₀ x₀))

theorem strictCone_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (x₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Interior (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (cone_def s f₀ l₀ c₀ x₀ i₀)
    ((Defined.arithmetic s (i₀.eq x₀))).neg)

theorem tight_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (x₀ : Shown B Γ α) (i₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Tight (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (kind_def s l₀ i₀ (Expr.const _ (normal A)))
    (Defined.imp ((Defined.arithmetic s (i₀.eq x₀))).neg
      (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        refine allObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B))))
          (Defined.imp (pos_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3)
          (Defined.imp (le_def s (c₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            exact (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).eq ((Expr.const _ (tag₀ A)).pair h4)))
              (cone_def s (f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (c₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) h4)))))))))

theorem heatOk_def (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (c₀ : Shown B Γ l) (x₀ : Shown B Γ α) :
    Defined B Γ (fun τ => HeatOK (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (cone_def s (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) h1)
        (tight_def s (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) h1)))
    (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (ordinary_def s (l₀.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)))
        (Defined.imp (le_def s (c₀.comp ((m2.trans (m3.trans m4)).ground B)) (h3.comp (m4.ground B)))
        (Defined.imp (link_def s (f₀.comp ((m2.trans (m3.trans m4)).ground B)) (h3.comp (m4.ground B)) (h2.comp ((m3.trans m4).ground B)) h4)
        (Defined.imp (cone_def s (f₀.comp ((m2.trans (m3.trans m4)).ground B)) (l₀.comp ((m2.trans (m3.trans m4)).ground B)) (c₀.comp ((m2.trans (m3.trans m4)).ground B)) (x₀.comp ((m2.trans (m3.trans m4)).ground B)) h4)
        (cone_def s (f₀.comp ((m2.trans (m3.trans m4)).ground B)) (l₀.comp ((m2.trans (m3.trans m4)).ground B)) (c₀.comp ((m2.trans (m3.trans m4)).ground B)) (x₀.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)))))))))

theorem firing_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (u₀ : Shown B Γ β) (x₀ : Shown B Γ γ) (c₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Firing (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (bare_def s d₀ p₀ l₀ u₀)
    (Defined.and (belongs_def s p₀ l₀ u₀ x₀)
    (Defined.and (heightAt_def s f₀ x₀ c₀)
    (heatOk_def s f₀ l₀ c₀ x₀))))


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Interior.real (p : Interior f l₀ c x i) (q : HeatOK f l₀ c x)
    (m : lookup f i w) : RealAbove w c := by
  intro j z l r
  obtain ⟨_,k,_⟩ := (q.1 _ p.1).2 p.2 _ _ _ m l r
  exact ⟨_,k⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Firing.owner (p : Firing d p₀ f l₀ u x c) : Kind l₀ x (normal A) := p.2.1.owner

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Firing.root (p : Firing d p₀ f l₀ u x c) : Cone f l₀ c x x :=
  ⟨.inl p.owner,.refl _ _⟩

#print axioms Interior.real
#print axioms firing_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
