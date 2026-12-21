import OneYTruth.WeakTR.PortWakeMove

/-! The three visible columns after the first exit. -/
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

noncomputable def exposeAt (A : Numbers B) (n j : ℕ) :=
  slot A (if j = 0 then 0 else 3*n+j)

abbrev Exposure (A : Numbers B) (n : ℕ) (v : Obj A) := Codes 0 3 (exposeAt A n) v

variable (show₀ : Exposure A k₀ v)
include show₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Exposure.at_root : lookup v (zero A) (zero A) := show₀.get (j:=0) le_rfl (by decide)

theorem Exposure.limits (r : lookup v i y) :
    mem i (slot A 3) ∧ mem y (slot A (tailSize k₀)) := by
  obtain ⟨j,_,n,rfl,rfl⟩ := show₀.read.mp r
  refine ⟨(slot_lt _ _ _).mpr n,?_⟩
  unfold exposeAt tailSize
  exact (slot_lt _ _ _).mpr (by split <;> omega)

theorem Exposure.order (p : lookup v i y) (q : lookup v j z) : mem i j ↔ mem y z := by
  obtain ⟨a,_,_,rfl,rfl⟩ := show₀.read.mp p
  obtain ⟨b,_,_,rfl,rfl⟩ := show₀.read.mp q
  unfold exposeAt
  rw [slot_lt,slot_lt]
  split <;> split <;> omega

theorem Exposure.columns (y : Obj A) : (∃ i, lookup v i y) ↔
    mem y (slot A (tailSize k₀)) ∧ ¬Span (zero A) (slot A (3*k₀)) y := by
  constructor
  · rintro ⟨_,r⟩
    refine ⟨(show₀.limits r).2,?_⟩
    obtain ⟨a,_,_,rfl,rfl⟩ := show₀.read.mp r
    unfold exposeAt
    rintro ⟨t,l⟩
    have m := (slot_lt A 0 _).mp t
    have h := l.elim (fun k => Nat.le_of_lt ((slot_lt A _ _).mp k))
      (fun k => Nat.le_of_eq (slot_inj k))
    split at m <;> split at h <;> omega
  rintro ⟨n,r⟩
  obtain ⟨j,u,rfl⟩ := (below_slot _ _ _).mp n
  by_cases t : j = 0
  · subst j
    exact ⟨_,show₀.at_root⟩
  have lt : 3*k₀ < j := by
    by_contra! h
    exact r ⟨(slot_lt A 0 j).mpr (by omega),h.lt_or_eq.elim
      (fun h => .inl ((slot_lt A _ _).mpr h)) (fun h => .inr (by rw [h]))⟩
  unfold tailSize at u
  have q := show₀.get (Nat.zero_le (j-3*k₀)) (by omega)
  rw [exposeAt,if_neg (show j-3*k₀ ≠ 0 by omega),show 3*k₀+(j-3*k₀) = j by omega] at q
  exact ⟨_,q⟩
end

#print axioms Exposure.columns

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
