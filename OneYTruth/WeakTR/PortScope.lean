import OneYTruth.WeakTR.PortCommonSteps

/-! The bound is on external letters alone. Private instructions can refer to larger lengths. -/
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


def Narrow (a w : Obj A) := ∀ i, Letters w i → Le i a
def LocalWords (a f : Obj A) := ∀ i w, lookup f i w → Narrow a w
def Scope (a z : Obj A) := ∃ d p f l, z = Diagram d p f l ∧ LocalWords a f

theorem commonRoot_def (f₀ : Shown B Γ p) (w₀ : Shown B Γ q) :
    Defined B Γ (fun τ => CommonRoot (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      (Defined.or (Defined.arithmetic s (h2.eq (w₀.comp ((m1.trans m2).ground B))))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (address_def s (h2.comp (m3.ground B)) (Expr.const _ (tag₁ A)) h3)))))

theorem common_def (w₀ : Shown B Γ p) (z₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Common (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (commonRoot_def s (h3.comp (m4.ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))

theorem narrow_def (a₀ : Shown B Γ p) (w₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Narrow (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.or (pos_def s (w₀.comp (m1.ground B)) h1 (Expr.const _ (formal A)))
        (pos_def s (w₀.comp (m1.ground B)) h1 (Expr.const _ (star A))))
      (le_def s h1 (a₀.comp (m1.ground B)))))

theorem localWords_def (a₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => LocalWords (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      (narrow_def s (a₀.comp ((m1.trans m2).ground B)) h2)))

theorem scope_def (a₀ : Shown B Γ p) (z₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Scope (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (localWords_def s (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h3.comp (m4.ground B)))))


theorem Common.step {o : Obj A} (awake : o ≠ tag₀ A) (nr : NoReal w)
    (p : Common w y) (t : RunMove J o a y z) : Common w z := by
  obtain ⟨_,_,_,_,rfl,h⟩ := p
  obtain ⟨_,frm,v⟩ := RunMove.unpack.mp t
  rcases v with ⟨_,_,_,_,k⟩|⟨_,_,_,k|k⟩
  · exact k.common s h nr frm
  · exact k.common s h nr frm
  exact k.common s h frm awake

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Scope.at_diagram : Scope a (Diagram d p₀ f l₀) ↔ LocalWords a f := by
  constructor
  · rintro ⟨_,_,_,_,h,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj h
    exact q
  exact fun q => ⟨_,_,_,_,rfl,q⟩

#print axioms Common.step
#print axioms scope_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
