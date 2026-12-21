import OneYTruth.WeakTR.PortRightAncestry

/-! Every displayed column is strictly taller than a gate. -/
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
open Local.Diagram.Static.Rows
section
omit s [Nonempty R] [Nonempty O]
theorem OnPath.le (u : mem y (width ht₀ A M ι₀)) (o : OnPath M ι₀ r x y) :
    Le x y := by
  obtain ⟨_,_,_,rfl,rfl,rfl,q|q⟩ := o
  · exact .inr (congrArg _ q.symm)
  exact .inl ((SetTree.lt_num _ _ _).mpr (ancestor_left ht₀ A _ _ _ _ _
    ((SetTree.lt_num _ _ _).mp u) q))
end
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

section
omit s [Nonempty R] [Nonempty O]
theorem Matches.visible (q : D i y) : IsOrd y := member_ord (numeral_ord _ _) (mt₀.ends q).2.2
theorem Matches.over_base (q : D i y) : mem (slot A 3) y :=
  (mt₀.ends q).2.1.down (mt₀.visible q) ((slot_lt A 3 7).mpr (by decide))

theorem Matches.tall (q : D i y) :
    ∃ h v, Stats ht₀ A M ι₀ y h v ∧ mem (tag₁ A) h := by
  obtain ⟨w,a,b,v,p,t,l,st,_⟩ := mt₀.rows q
  refine ⟨_,_,st,mt₀.owner_height (j:=i) ⟨?_,_,⟨_,p,t⟩,l⟩⟩
  obtain ⟨_,_,rfl,_⟩ := st
  exact numeral_ord _ _

theorem Matches.next (q : D i y) (h : Receipt ht₀ M ι₀ K x a e m)
    (l : Leg M ι₀ (zero A) y x) : mem y a := by
  obtain ⟨_,_,st,p⟩ := mt₀.tall q
  rcases SetTree.Build.compare _ _ (mt₀.visible q) h.begin_ord with t|t|t
  · exact t
  · exact (SetTree.irrefl _ ((h.short (.inr t.symm) (mt₀.ends q).2.2 l st) ▸ p)).elim
  exact (SetTree.irrefl _ ((h.short (.inl t) (mt₀.ends q).2.2 l st) ▸ p)).elim
end
#print axioms Matches.next

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
