import OneYTruth.WeakTR.PortExposeSpine

/-! The suppressed interval is precisely the k dormant triples, including when k is zero. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀) (tr₀ : Three bound m w' g' p₁ f' l₁)
    (show₀ : Exposure A k₀ v)
include cfg tr₀ show₀

omit [Nonempty N] [Nonempty R] in
theorem Exposure.audience : Audience k₀ (lookup v) (tag₁ A) (slot A 3) p₁ l₁
    (slot A (tailSize k₀)) p₀ f l₀ := by
  refine ⟨show₀.spine s cfg tr₀,?_,fun t p => show₀.labels cfg tr₀ t p⟩
  intro y
  rw [show₀.columns]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · intro h
    exact ⟨_,_,z_one A,cfg.rest,h⟩
  rintro ⟨x,z,r,nap,h⟩
  obtain rfl : x = zero A := ((later_one A).2 _ r).resolve_left (SetTree.zero _ _)
  obtain rfl := nap.1.2.1.end_unique cfg.rest.1.2.1 (member_ord (numeral_ord _ _) nap.1.1)
    (numeral_ord _ _)
  exact h

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

omit tr₀ in
theorem Exposure.first (r : lookup v i x) (q : Ordinary l₀ x) : x = zero A ∧ i = zero A := by
  obtain rfl := cfg.only (show₀.limits r).2 q
  obtain ⟨j,_,_,rfl,e⟩ := show₀.read.mp r
  have n := slot_inj (show slot A 0 = exposeAt A k₀ j from e)
  have eq : j = 0 := by split at n <;> omega
  exact ⟨rfl,by rw [eq]; rfl⟩

theorem Exposure.links (tickets : Obj A) : RowLinks (lookup v) b (tag₁ A) tickets f l₀ f' := by
  intro i y j z p q
  obtain ⟨rfl,rfl⟩ := show₀.first cfg p q
  refine iff_of_false ?_ (fun ⟨_,_,r,_⟩ => cfg.stops r)
  rintro ⟨_,r,t⟩
  obtain rfl := tr₀.words.unique tr₀.columns.root r
  exact tr₀.root.stop _ _ t

theorem Exposure.sizes (tickets : Obj A) :
    RowSizes (lookup v) b bound (tag₁ A) (tag₁ A) tickets f l₀ f' l₁ := by
  intro i y p q
  obtain ⟨rfl,rfl⟩ := show₀.first cfg p q
  exact ⟨fun _ => ⟨tr₀.kind (show₀.limits p).1,_,tr₀.columns.root,tr₀.root.locked.1⟩,
    fun n => (n.2 n.1).elim,fun n => (n (z_one A)).elim⟩
end

#print axioms Exposure.audience
#print axioms Exposure.sizes

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
