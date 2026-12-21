import OneYTruth.WeakTR.PortHeatBlueUnit

/-! Simultaneous row shifts on the two sides. An insertion carries the same copy index on both sides. -/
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


def Paired (r r' k i j t w : Obj A) :=
  (ShiftRow r k i j ∧ ShiftRow r' k t w) ∨
  (i = r ∧ t = r' ∧ ∃ a, mem a k ∧ Plus r a j ∧ Plus r' a w)

variable (or₀ : IsOrd r) (or₁ : IsOrd r') (ok : IsOrd k)
    (pos : mem (zero A) r) (pos' : mem (zero A) r')

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Paired.slides (p : Paired r r' k i j t w) :
    Slide r k i j ∧ Slide r' k t w := by
  rcases p with ⟨a,b⟩|⟨rfl,rfl,_,l,a,b⟩
  · exact ⟨.inl a,.inl b⟩
  exact ⟨.inr ⟨rfl,_,l,a⟩,.inr ⟨rfl,_,l,b⟩⟩

include or₀ ok pos in
theorem Paired.raw (o : IsOrd i) (eq : t = r' → i = r)
    (p : Slide r' k t w) : ∃ j, Paired r r' k i j t w := by
  rcases p with q|⟨h,_,l,t⟩
  · obtain ⟨_,a⟩ := ShiftRow.total s or₀ ok pos o
    exact ⟨_,.inl ⟨a,q⟩⟩
  obtain ⟨_,a⟩ := plus s or₀ (member_ord ok l)
  exact ⟨_,.inr ⟨eq h,h,_,l,a,t⟩⟩

include or₁ ok pos' in
theorem Paired.visible (o : IsOrd t) (eq : i = r → t = r')
    (p : Slide r k i j) : ∃ w, Paired r r' k i j t w := by
  rcases p with q|⟨h,_,l,t⟩
  · obtain ⟨_,a⟩ := ShiftRow.total s or₁ ok pos' o
    exact ⟨_,.inl ⟨q,a⟩⟩
  obtain ⟨_,a⟩ := plus s or₁ (member_ord ok l)
  exact ⟨_,.inr ⟨h,eq h,_,l,t,a⟩⟩

include ok or₀ in
theorem Paired.single (p : Paired r r' k i j t w) (q : Paired r r' k i j t w') :
    w = w' := by
  rcases p with ⟨a,b⟩|⟨_,_,_,l,a,b⟩ <;> rcases q with ⟨c,d⟩|⟨_,_,_,n,c,d⟩
  · exact ShiftRow.single s ok b d
  · exact (a.off s or₀ ok ⟨_,n,c⟩).elim
  · exact (c.off s or₀ ok ⟨_,l,a⟩).elim
  obtain rfl := sum_index s (member_ord ok l) (member_ord ok n) a c
  exact b.unique s (member_ord ok l) d

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ShiftRow.after (p : ShiftRow r k i j) (l : Le r i) : Le r j := by
  rcases p with ⟨_,rfl⟩|⟨_,_,t,_,_,q⟩
  · exact l
  exact t.le.chain q.le q.ord

#print axioms Paired.single

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
