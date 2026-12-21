import OneYTruth.WeakTR.PortRightLower

/-! Bottom ancestry and connectivity of every lower row, including chips and unconsumed exits. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

omit jt hot in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem owned_meets (own : Owned f i y a) (o : IsOrd a)
    (p : Link f j i w) : Meets f j i w := by
  obtain ⟨h,rfl⟩ := (own _ _).mp p
  exact fun _ z n => .edge ((own _ _).mpr ⟨⟨z,.inl (Le.down h.2 o n)⟩,rfl⟩)

theorem hot_meets (p : Link W₀ j v w) :
    Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
  have n := hot.tab.full.domain p.choose_spec.1
  have ord (o : Ordinary l₂ v) :
      Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
    obtain ⟨_,_,_,_,q⟩ := hot.map.all s n
    exact ordinary_meets s hot jt q ((hot.ord_copy s q).mp o) p
  rcases hot_point s jt hot n with ⟨c,_⟩|⟨c,_⟩|⟨_,_,a,b,_,t⟩|⟨_,_,_,_,_,a,t⟩
  · exact ord (.inl c)
  · exact ord (.inr c)
  · obtain ⟨_,rfl⟩ := (t _ _).mp p
    refine ⟨?_,owned_meets t b.1 p,a.owner⟩
    rcases a with ⟨_,u,_⟩|⟨_,_,u,_,v,_⟩
    · exact .edge u
    exact (Trace.edge u).trans (.edge v)
  obtain ⟨_,rfl⟩ := (t _ _).mp p
  refine ⟨?_,owned_meets t (numeral_ord _ _) p,a.owner⟩
  obtain ⟨_,u,_,_,v,_,q,_⟩ := a
  exact (Trace.edge u).trans ((Trace.edge v).trans (.edge q))

#print axioms hot_meets

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
