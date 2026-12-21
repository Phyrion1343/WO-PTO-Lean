import OneYTruth.WeakTR.PortSinglePaid

/-! Heating commutes with the extra first position. Inserted seam rows project to the old physical pivot. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
include ht₀ in
theorem add_later (t : Register.Later i j) (n : mem j (omega A)) (h : mem k (omega A))
    (a : Plus i k x) (b : Plus j k y) : Register.Later x y := by
  have m := (omega_ord _).1 _ n _ t.1
  obtain ⟨_,u,v,_⟩ := finite_shift s ht₀ m h m (.inr rfl)
  obtain ⟨_,w,z,_⟩ := finite_shift s ht₀ n h m (.inl t.1)
  have o := member_ord (omega_ord _) h
  obtain rfl := a.unique s o u
  obtain rfl := b.unique s o w
  exact ShiftRow.next s o v z t t.1 (member_ord (omega_ord _) m)

include ht₀ in
theorem Level.slide (row : Level i j) (cut : Register.Later r r')
    (p : mem (zero A) r) (c : mem r' (omega A)) (n : mem j (omega A)) (h : mem k (omega A))
    (t : Slide r' k j j') : ∃ i', Level i' j' ∧ Slide r k i i' ∧ mem i' (omega A) := by
  have ord := member_ord (omega_ord _) n
  have oc := member_ord (omega_ord _) c
  have oc₀ := member_ord oc cut.1
  have ok := member_ord (omega_ord _) h
  have ci := (omega_ord _).1 _ c _ cut.1
  have ni := (row.inside ord).up (omega_ord _) n
  have below (ne : j ≠ tag₁ A) : mem j r' → mem i r := by
    intro m
    rcases row with ⟨_,t|⟨rfl,rfl⟩⟩
    · exact Le.down (cut.2 _ m) oc₀ t.1
    exact (ne rfl).elim
  by_cases e : j = tag₁ A
  · subst j
    have q₀ : mem (tag₁ A) r' := (first_le oc₀ p).up oc cut.1
    have value : j' = tag₁ A := by
      rcases t with t|⟨eq,_⟩
      · exact ShiftRow.single s ok t (.inl ⟨q₀,rfl⟩)
      exact (SetTree.irrefl _ (eq ▸ q₀)).elim
    subst j'
    obtain rfl := row.unique .one ord
    rcases first_le oc₀ p with m|eq
    · exact ⟨_,.one,.inl (.inl ⟨m,rfl⟩),ni⟩
    subst r
    rcases at_zero ok with rfl|pos
    · exact ⟨_,.one,.inl (ShiftRow.up s (sum_zero s oc₀) oc₀),ni⟩
    exact ⟨_,.one,.inr ⟨rfl,_,pos,sum_zero s oc₀⟩,ni⟩
  rcases t with (⟨m,rfl⟩|s₀)|⟨rfl,_,m,a⟩
  · exact ⟨_,row,.inl (.inl ⟨below e m,rfl⟩),ni⟩
  · have le := (show ShiftRow r' k j j' from .inr s₀)
    obtain ⟨_,_,_,_,q,_⟩ := s₀
    have l := q.le
    have ij := row.2.resolve_right (by
      rintro ⟨_,rfl⟩
      exact opposite ord l ((first_le oc₀ p).up oc cut.1))
    have ir := (later_le cut ij oc ord).mp l
    obtain ⟨_,u,v,w⟩ := finite_shift s ht₀ ni h ci ir
    obtain ⟨_,a,b,_⟩ := finite_shift s ht₀ n h c l
    obtain rfl := ShiftRow.single s ok le b
    exact ⟨_,⟨u.le.down u.ord row.1,.inl (add_later s ht₀ ij n h u a)⟩,.inl v,w⟩
  obtain rfl := row.unique (.lift p cut) oc
  have small := (omega_ord _).1 _ h _ m
  obtain ⟨_,v,w⟩ := finite_add s ht₀ ci small
  exact ⟨_,⟨v.le.down v.ord p,.inl (add_later s ht₀ cut c small v a)⟩,
    .inr ⟨rfl,_,m,v⟩,w⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
