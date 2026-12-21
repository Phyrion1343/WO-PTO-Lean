import OneYTruth.WeakTR.PortHeatLedger

/-! Access rules for the heat ticket table. Old and inserted indices are disjoint. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

variable (tab : Reticket F f l₀ r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap)
include tab

theorem Burn.retained (p : Image h k y v) (pl : HasPlace W₀ j v)
    (a : Retain f l₀ r x y k i j) :
    Tick tickets' v j m w ↔ mem m Θ₀ ∧ mem w cap ∧
      ∃ z, Tick tickets y i m z ∧ Adjust f l₀ r x reds r' y k i z w := by
  rw [tab p pl]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · rintro (⟨cy,_,_,_,lt,q,_⟩|⟨i',z,b,u⟩)
    · exact ((a.resolve_right (fun t => t.1 cy)).2.off s hot.ord (hot.count p) ⟨_,lt,q⟩).elim
    have eq : i = i' := by
      rcases a with ⟨c,t⟩|⟨n,rfl⟩
      · exact t.inj s (hot.count p) (b.resolve_right (fun m => m.1 c)).2
      exact (b.resolve_left (fun m => n m.1)).2.symm
    subst i'
    exact ⟨_,u⟩
  rintro ⟨_,q,t⟩
  exact .inr ⟨_,_,a,q,t⟩

theorem Burn.fresh (p : Image h k y v) (pl : HasPlace W₀ j v)
    (cy : Cone f l₀ r x y) (a : Insert r k j) :
    Tick tickets' v j m w ↔ mem m Θ₀ ∧ mem w cap ∧ m = m₀ ∧ Fresh F r k j w := by
  rw [tab p pl]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,fun t => .inl ⟨cy,t⟩⟩
  rintro (⟨_,h⟩|⟨_,_,b,_⟩)
  · exact h
  exact ((b.resolve_right (fun t => t.1 cy)).2.off s hot.ord (hot.count p) a).elim

omit hot tab
theorem Fresh.single (ok : IsOrd k) (p : Fresh F r k j v) (q : Fresh F r k j w) : v = w := by
  obtain ⟨_,_,l,a,b,t⟩ := p
  obtain ⟨_,_,l',a',b',t'⟩ := q
  obtain rfl := sum_index s (member_ord ok l) (member_ord ok l') a a'
  have h : ∀ {i v}, Time F i v → IsOrd i := by
    rintro i v ⟨_,rfl,_⟩
    exact numeral_ord _ _
  obtain rfl := later_same b b' (h t) (h t')
  exact Time.single F t t'

theorem Adjust.single (ok : IsOrd k) (oi : IsOrd i)
    (p : Adjust f l₀ r x reds r' y k i z v) (q : Adjust f l₀ r x reds r' y k i z w) :
    v = w := by
  have off : Cone f l₀ r x y → Le r i → ¬mem x reds →
      (¬Cone f l₀ r x y ∨ mem i r ∨ mem x reds) → False := by
    rintro c l n (h|h|h)
    · exact h c
    · exact opposite oi l h
    exact n h
  rcases p with ⟨c,l,n,a⟩|⟨u,rfl⟩ <;> rcases q with ⟨d,t,m,b⟩|⟨v,rfl⟩
  · exact ShiftRow.single s ok a b
  · exact (off c l n v).elim
  · exact (off d t m u).elim
  rfl

#print axioms Burn.retained
#print axioms Burn.fresh

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
