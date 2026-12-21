import OneYTruth.WeakTR.PortRemainingPayments

/-! Endpoints in (13). Foreign columns have the identity coordinate. The image of an endpoint is the last position of its interval. -/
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


def Endpoint (b homes tickets y i j : Obj A) :=
  (mem y homes ∧ Coord b tickets y i j) ∨ (¬mem y homes ∧ j = i)

theorem endpoint_low (b₀ : Shown B Γ p) (g₀ : Shown B Γ q) (t₀ : Shown B Γ l) (y₀ : Shown B Γ α) (i₀ : Shown B Γ β) (j₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Endpoint (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (y₀.mem g₀))
      (coord_low s b₀ t₀ y₀ i₀ j₀))
    (Defined.and ((Defined.arithmetic s (y₀.mem g₀))).neg
      (Defined.arithmetic s (j₀.eq i₀))))


section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
theorem Endpoint.local_iff (h : mem y homes) :
    Endpoint b homes tickets y i j ↔ Coord b tickets y i j :=
  ⟨fun p => (p.resolve_right (fun q => q.1 h)).2,fun p => .inl ⟨h,p⟩⟩

theorem Endpoint.away (h : ¬mem y homes) :
    Endpoint b homes tickets y i j ↔ j = i :=
  ⟨fun p => (p.resolve_left (fun q => h q.1)).2,fun p => .inr ⟨h,p⟩⟩

theorem Endpoint.fixed (o : IsOrd b) (l : Le i b) :
    Endpoint b homes tickets y i j ↔ j = i := by
  by_cases h : mem y homes
  · rw [Endpoint.local_iff h]
    exact ⟨fun p => p.low o l,fun e => .inl ⟨l,e⟩⟩
  exact Endpoint.away h
end


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

include src bill bank₀ next₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
omit next₀ in
theorem TicketRows.endpoint (l : HasPlace f i y) : ∃ w, Endpoint b homes tickets y i w := by
  by_cases h : mem y homes
  · obtain ⟨_,r⟩ := bill.1.coord h l bank₀.base (l.ord src.words)
    exact ⟨_,.inl ⟨h,r⟩⟩
  exact ⟨_,.inr ⟨h,rfl⟩⟩

omit src next₀ in
theorem Endpoint.single (l : HasPlace f i y ∨ i = zero A)
    (p : Endpoint b homes tickets y i j) (q : Endpoint b homes tickets y i k) : j = k := by
  rcases l with l|rfl
  · by_cases h : mem y homes
    · exact bill.1.single h l bank₀.base ((local_iff h).mp p) ((local_iff h).mp q)
    exact ((away h).mp p).trans ((away h).mp q).symm
  have z := (at_zero bank₀.base).symm
  exact ((fixed bank₀.base z).mp p).trans ((fixed bank₀.base z).mp q).symm

omit src in
theorem Endpoint.position (l : HasPlace f i y) (p : Endpoint b homes tickets y i j) :
    Position b homes tickets y i j := by
  rcases p with ⟨h,p⟩|p
  · exact .inl ⟨h,bill.1.at_end bank₀ next₀ h l p⟩
  exact .inr p
end

theorem Endpoint.strict (l : HasPlace f j y) (p : Endpoint b homes tickets y i v)
    (q : Endpoint b homes tickets y j w) (lt : mem i j) : mem v w := by
  by_cases h : mem y homes
  · exact bill.1.strict s src bank₀ next₀ h l ((local_iff h).mp p) ((local_iff h).mp q) lt
  rwa [(away h).mp p,(away h).mp q]

#print axioms Endpoint.strict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
