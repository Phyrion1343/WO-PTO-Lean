import OneYTruth.WeakTR.PortLiteralGuard

/-! Assign C₀ ranks to every nonempty positive suffix. Only the preparation path has a fixed external length. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem WorkPath.cost {j : ℕ} (book : Ledger ht₀ M t K) (p : WorkPath M j) :
    ∃ x, K (num A (atNum A j)) x := by
  induction p with
  | start => exact book.assigns _ (full A _) (Base.work_good s ht₀ M A)
  | @next i j p l d w ih =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,q,_⟩ := follow_work s book a (work_code ht₀ A ⟨l,d,w⟩)
    exact ⟨_,q⟩

theorem new_cost {k : N} (book : Ledger ht₀ M t K)
    (cl : B.test (cleanIndex M) ι₀ (A.raw.S k)) (e : (widthNo ht₀ M).app ι₀ = A.raw.S k)
    (l : B.test lessIndex A.raw.zero k) (d : B.test (stepIndex M) ι₀ ι₁)
    (u : B.test lessIndex A.raw.zero ((countNo ht₀ M).app ι₁)) :
    ∃ v x, K (num A v) x ∧ Synced A M ι₁ v k := by
  obtain ⟨v,p,g⟩ := prepare_six M
  obtain ⟨_,a⟩ := p.cost s book
  obtain ⟨b,c,f,h,r⟩ := two_choices ht₀ A M _ _ _ g cl e l d u
  obtain ⟨_,y,_⟩ := follow_work s book a (raw_work ht₀ A _ _ _ f)
  obtain ⟨_,z,_⟩ := follow_work s book y (raw_work ht₀ A _ _ _ h)
  exact ⟨_,_,z,r⟩

omit s [Nonempty R] [Nonempty O] in
theorem cost_ordinal (book : Ledger ht₀ M t K) (v : K (num A ι₀) x) : IsOrd x :=
  member_ord book.ord (book.valid _ _ v).2.2

#print axioms new_cost


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
