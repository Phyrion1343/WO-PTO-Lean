import OneYTruth.WeakTR.PortBind

/-! Number the installed forest in the final interval, allowing an empty answer. -/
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

def Offset (g i v : Obj A) := Image g (tag₁ A) i v

omit [Nonempty N] [Nonempty R] in
theorem offset_low (g : Obj A) : WRel (Offset g) := image_low s _ _

variable (add₀ : SumScale u d g e)
include add₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem offset_bound (p : Offset g i v) : mem i d ∧ Le u v ∧ mem v e :=
  add₀.bound p

omit [Nonempty N] [Nonempty R] in
theorem offset_suffix : Suffix (Offset g) u d e := by
  refine ⟨offset_low s _,fun _ _ _ a b => add₀.single a b,fun p =>
    ⟨(add₀.bound p).1,(add₀.bound p).2.2⟩,add₀.total,?_,?_,fun p q => (add₀.less p q).symm⟩
  · intro i v p q
    have h := add₀.bound p
    exact opposite (member_ord add₀.ord h.2.2) h.2.1 q
  intro v m
  rcases SetTree.Build.compare _ _ (member_ord add₀.ord m)
    (add₀.start.ord add₀.ord) with l|l
  · exact .inl l
  exact .inr (add₀.onto v (l.symm.imp id Eq.symm) m)

theorem finite_sum (p : mem u (omega A)) (q : mem d (omega A)) : mem e (omega A) := by
  have low : WRel (Offset g) := offset_low s _
  obtain ⟨z,k,t⟩ := SmallSet.finite_image s (J:=Offset g) low
    (fun _ _ _ a b => add₀.single a b) (finite_num s q)
  obtain ⟨v,n,m⟩ := SmallSet.union s (finite_num s p) k
  have eq : e = v := by
    apply SetTree.ext
    intro i
    rw [m,t]
    constructor
    · intro l
      rcases (offset_suffix s add₀).cover _ l with h|⟨_,r⟩
      · exact .inl h
      exact .inr ⟨_,(add₀.bound r).1,r⟩
    rintro (h|⟨_,_,h⟩)
    · exact add₀.start.down add₀.ord h
    exact (add₀.bound h).2.2
  exact finite_ord s add₀.ord (eq.symm ▸ n)

omit add₀ in
theorem offset (p : mem u (omega A)) (q : mem d (omega A)) :
    ∃ g e, SumScale u d g e ∧ mem e (omega A) := by
  obtain ⟨_,_,h⟩ := sum_scale s (member_ord (omega_ord _) p) (member_ord (omega_ord _) q)
  exact ⟨_,_,h,finite_sum s h p q⟩

#print axioms offset
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
