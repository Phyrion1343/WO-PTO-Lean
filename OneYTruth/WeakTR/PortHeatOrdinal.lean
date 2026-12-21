import OneYTruth.WeakTR.PortHeatCharges

/-! A coordinate in the second summand is the sum up to its index. The index can be a limit. -/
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


variable (sc : SumScale a b g d)
include sc

theorem term_eq (o : IsOrd b) (p : lookup g (pair (tag₁ A) i) x)
    (q : Plus a i y) : x = y := by
  obtain ⟨_,t⟩ := q
  have z := scale_iff.mp t
  have r := sc.bound p
  have oi := member_ord o r.1
  rcases SetTree.Build.compare _ _ (member_ord sc.ord r.2.2) z.ord with l|l|l
  · obtain ⟨_,v⟩ := z.onto _ r.2.1 l
    have n := (z.bound v).1
    obtain ⟨_,w⟩ := sc.total _ (o.1 _ r.1 _ n)
    have e := agree_scales s sc z o oi w v
    exact (SetTree.irrefl _ (e ▸ (sc.less w p).mpr n)).elim
  · exact l
  obtain ⟨_,w⟩ := sc.onto _ z.start (sc.ord.1 _ r.2.2 _ l)
  obtain ⟨_,v⟩ := z.total _ ((sc.less w p).mp l)
  have e := agree_scales s sc z o oi w v
  exact (SetTree.irrefl _ (e ▸ (z.bound v).2.2)).elim

theorem term_plus (o : IsOrd b) (p : lookup g (pair (tag₁ A) i) x) : Plus a i x := by
  obtain ⟨_,q⟩ := plus s (sc.start.ord sc.ord) (member_ord o (sc.bound p).1)
  exact term_eq s sc o p q ▸ q
omit sc

theorem sum_lt (o : IsOrd j) (p : Plus a i x) (q : Plus a j y) (l : mem i j) : mem x y := by
  obtain ⟨_,t⟩ := q
  have sc := scale_iff.mp t
  obtain ⟨_,w⟩ := sc.total _ l
  exact term_eq s sc o w p ▸ (sc.bound w).2.2

theorem sum_index (oi : IsOrd i) (oj : IsOrd j) (p : Plus a i x) (q : Plus a j x) : i = j := by
  rcases SetTree.Build.compare _ _ oi oj with l|l|l
  · exact (SetTree.irrefl _ (sum_lt s oj p q l)).elim
  · exact l
  exact (SetTree.irrefl _ (sum_lt s oi q p l)).elim

theorem sum_before (o : IsOrd j) (q : Plus a j y) (l : Le a x) (r : mem x y) :
    ∃ i, mem i j ∧ Plus a i x := by
  obtain ⟨_,t⟩ := q
  have sc := scale_iff.mp t
  obtain ⟨_,v⟩ := sc.onto _ l r
  exact ⟨_,(sc.bound v).1,term_plus s sc o v⟩

theorem sum_zero (o : IsOrd a) : Plus a (zero A) a := by
  obtain ⟨_,v⟩ := plus s o (zero_ord _)
  exact v.zero_right ▸ v

#print axioms sum_before

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
