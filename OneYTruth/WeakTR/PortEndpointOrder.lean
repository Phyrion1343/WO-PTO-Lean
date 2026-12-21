import OneYTruth.WeakTR.PortEndpoints

/-! The preimage of the prefix through a stretched seam is exactly the old prefix. -/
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


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

include src bill bank₀ next₀

omit next₀ s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Endpoint.ord (l : HasPlace f i y ∨ i = zero A) (p : Endpoint b homes tickets y i j) :
    IsOrd j := by
  rcases l with h|rfl
  · rcases p with ⟨h₀,t⟩|⟨_,rfl⟩
    · exact member_ord bank₀.cap (bill.1.boundary bank₀ h₀ h t)
    exact h.ord src.words
  rw [(fixed bank₀.base (at_zero bank₀.base).symm).mp p]
  exact zero_ord _

omit next₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TicketRows.below (l : HasPlace f j y) (w : Le i j) :
    ∃ v, Endpoint b homes tickets y i v := by
  rcases at_zero (w.ord (l.ord src.words)) with rfl|z
  · exact ⟨_,(Endpoint.fixed bank₀.base (at_zero bank₀.base).symm).mpr rfl⟩
  exact bill.endpoint src bank₀ (l.earlier src.words w z)

theorem Endpoint.prefix (l : HasPlace f i y) (r : HasPlace f j y ∨ j = zero A)
    (p : Position b homes tickets y i v) (q : Endpoint b homes tickets y j w) :
    Le v w ↔ Le i j := by
  have oi := l.ord src.words
  have oj : IsOrd j := r.elim (fun h => h.ord src.words) (fun e => e.symm ▸ zero_ord A)
  have ow := q.ord src bill bank₀ r
  rcases SetTree.Build.compare _ _ oi oj with h|h|h
  · have m := r.resolve_right (by rintro rfl; exact SetTree.zero _ _ h)
    exact iff_of_true (.inl ((q.position bill bank₀ next₀ m).strict s src bill bank₀ next₀ m p h))
      (.inl h)
  · subst j
    have u : Le v w := by
      by_cases hy : mem y homes
      · exact ((Position.local_iff hy).mp p).upper bill.1 bank₀ hy l ((local_iff hy).mp q)
      rw [(away hy).mp q,(Position.away hy).mp p]
      exact .inr rfl
    exact iff_of_true u (.inr rfl)
  have lt : mem w v := by
    by_cases hy : mem y homes
    · exact ((Position.local_iff hy).mp p).lower s src bill.1 bank₀ next₀ hy l ((local_iff hy).mp q) h
    rwa [(away hy).mp q,(Position.away hy).mp p]
  exact iff_of_false (fun n => opposite ow n lt) (fun n => opposite oj n h)

theorem Endpoint.segment (l : HasPlace f j y) (q : Endpoint b homes tickets y j w)
    (n : mem i j) (p : Endpoint b homes tickets y i v) (t : Span v w z) :
    ∃ a, Span i j a ∧ Position b homes tickets y a z := by
  have r : HasPlace f i y ∨ i = zero A := by
    rcases at_zero (member_ord (l.ord src.words) n) with rfl|zz
    · exact .inr rfl
    exact .inl (l.earlier src.words (.inl n) zz)
  have qw := q.position bill bank₀ next₀ l
  rcases t.2 with b|rfl
  · have pos := Le.up (at_zero (p.ord src bill bank₀ r)).symm
      (member_ord (q.ord src bill bank₀ (.inl l)) b) t.1
    obtain ⟨a,h,k,e⟩ := qw.predecessor s src bill bank₀ next₀ l pos b
    have d : ¬Le a i := fun f => opposite (p.ord src bill bank₀ r)
      ((p.prefix s src bill bank₀ next₀ h r e).mpr f) t.1
    rcases SetTree.Build.compare _ _ (h.ord src.words) (member_ord (l.ord src.words) n) with z|z|z
    · exact (d (.inl z)).elim
    · exact (d (.inr z)).elim
    exact ⟨_,⟨z,k⟩,e⟩
  exact ⟨_,⟨n,.inr rfl⟩,qw⟩

#print axioms Endpoint.segment

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
