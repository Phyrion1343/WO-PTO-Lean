import OneYTruth.WeakTR.PortLayoutLow

/-! The actual word component of a successor, as a low relation in the list and the output. A witness contains only internally coded objects. -/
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

def Builds (f g h t x u e w : Obj A) := Exact (ValueAt f g h t x u) e w

theorem value_def (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (t₀ : Shown B Γ α) (x₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (v₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => ValueAt (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (column_low s (f₀.comp ((m1.trans m2).ground B)) (h₀.comp ((m1.trans m2).ground B)) (t₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (u₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (z₀.comp ((m1.trans m2).ground B)))))

theorem builds_def (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (t₀ : Shown B Γ α) (x₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (e₀ : Shown B Γ δ) (w₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Builds (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (w₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (value_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (t₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))


def WordStep (f u x j t w : Obj A) :=
  ∃ a b g e h, ListAt f u x j a t ∧ Packed x u a b g e h ∧ Builds f g h t x u e w

theorem wordStep_low (f₀ : Shown B Γ p) (u₀ : Shown B Γ q) (x₀ : Shown B Γ l) (j₀ : Shown B Γ α) (t₀ : Shown B Γ β) (w₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => WordStep (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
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
    exact (Defined.and (listAt_low s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (j₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))
      (Defined.and (packed_low s (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) h5)
      (builds_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h3.comp ((m4.trans m5).ground B)) h5 (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h4.comp (m5.ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B))))))

theorem wordStep_rel (f u x j : Obj A) : WRel (WordStep f u x j) :=
  fun a b => wordStep_low s (.const _ _) (.const _ _) (.const _ _) (.const _ _) a b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Input.other (p : Input f d x u j a t) (q : ListAt f u x j a' h) :
    Input f d x u j a' h :=
  ⟨p.words,p.all,p.prior,p.chains,p.pay,p.fits,q⟩

theorem Input.realize_step (p : Input f d x u j a t) (n : mem u (omega A))
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene) (v : mem f scene)
    (a' h : Obj A) (q : ListAt f u x j a' h) :
    ∃ y, WordStep f u x j h y ∧ mem y scene := by
  obtain ⟨_,_,_,_,_,r,z,m,_⟩ := (p.other q).realize s n cl nums v
  exact ⟨_,⟨_,_,_,_,_,q,(packed_iff s).mpr r,z⟩,m⟩

#print axioms Input.realize_step
#print axioms wordStep_rel
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
