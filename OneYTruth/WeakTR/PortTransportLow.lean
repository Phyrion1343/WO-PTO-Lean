import OneYTruth.WeakTR.PortAddressOrder

/-! Low formulas for the full ordinary copy and the seam. The copy number is a variable of the formula. -/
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

omit [Nonempty N] [Nonempty R] in
theorem im_low (h₀ : Shown B Γ p) (k₀ : Shown B Γ q) (i₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Image (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.arithmetic s (h₀.entry (k₀.pair i₀) y₀))

theorem switch_low (h₀ : Shown B Γ p) (k₀ : Shown B Γ q) (x₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ChangeLetter (Image (p τ) (q τ)) (l τ) (α τ)) := by
  exact (Defined.or (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans m2).ground B)).eq ((Expr.const _ (tag₀ A)).pair (h1.comp (m2.ground B)))))
        (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans m2).ground B)).eq ((Expr.const _ (tag₀ A)).pair h2)))
        (im_low s (h₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2))))
    (Defined.and (by
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact ((Defined.arithmetic s ((x₀.comp (m3.ground B)).eq ((Expr.const _ (tag₀ A)).pair h3)))).neg)
      (Defined.arithmetic s (y₀.eq x₀))))


def CopyPart (h k u v : Obj A) :=
  ∃ a b x y, u = triple a b x ∧ v = triple a b y ∧ ChangeLetter (Image h k) x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem copy_iff : CopyPart h k u v ↔ MapPart Eq (Image h k) u v := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,l⟩
    exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,l⟩
  rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,l⟩
  exact ⟨_,_,_,_,rfl,rfl,l⟩

theorem copy_part_low (h₀ : Shown B Γ p) (k₀ : Shown B Γ q) (u₀ : Shown B Γ l) (v₀ : Shown B Γ α) :
    Defined B Γ (fun τ => CopyPart (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair (h3.comp (m4.ground B))))))
      (Defined.and (Defined.arithmetic s ((v₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair h4))))
      (switch_low s (h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (k₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h3.comp (m4.ground B)) h4))))

theorem renamed_low (h₀ : Shown B Γ p) (k₀ : Shown B Γ q) (f₀ : Shown B Γ l) (g₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ∀ v, mem v (α τ) ↔ ∃ u, mem u (l τ) ∧ CopyPart (p τ) (q τ) u v) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (g₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact (Defined.and (Defined.arithmetic s (h2.mem (f₀.comp ((m1.trans m2).ground B))))
          (copy_part_low s (h₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) h2 (h1.comp (m2.ground B)))))))

theorem shift_low (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l)
    (d : Shown B Γ α) : Defined B Γ (fun z => Transport Eq (Image (p z) (q z)) (l z) (α z)) :=
  (renamed_low s a b c d).congr (by intro z; simp only [Transport,copy_iff])

#print axioms shift_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
