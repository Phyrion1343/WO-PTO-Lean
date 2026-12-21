import OneYTruth.WeakTR.PortHeatPaths

/-! Section 5.3. The endpoint of an inserted row belongs to the earlier copy indexed by that row. -/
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


theorem Burn.inserted_peak (p : Image h k y v) (cone : Cone f l₀ r x y)
    (lt : mem k' k) (a : Plus r k' j) (q : Image h k' x w) :
    Peak W₀ j v w := by
  obtain ⟨_,t⟩ := hot.map.full ((hot.map.eq _ _ _).mp p).1 hot.map.first
  have rt : RouteAt f l₀ r x y k r j := .inl ⟨cone,.inr ⟨rfl,_,lt,a⟩⟩
  exact ⟨(hot.path s p cone.1 cone.2 rt t).1.trans
    (hot.head_path s t q (.inl lt) a (a.le.down a.ord hot.positive) (.inr rfl)),
    hot.head_height s q a⟩

omit hot
def Retain (f l r x y k i j : Obj A) :=
  (Cone f l r x y ∧ ShiftRow r k i j) ∨ (¬Cone f l r x y ∧ i = j)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Retain.route (p : Retain f l₀ r x y k i j) : RouteAt f l₀ r x y k i j :=
  p.imp_left (fun h => ⟨h.1,.inl h.2⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Retain.low (lt : mem i r) : Retain f l₀ r x y k i i := by
  by_cases cy : Cone f l₀ r x y
  · exact .inl ⟨cy,.inl ⟨lt,rfl⟩⟩
  exact .inr ⟨cy,rfl⟩

include hot

theorem Burn.height (p : Image h k y v) (ord : Ordinary l₀ y)
    (a : HeightAt f y i) (route : Retain f l₀ r x y k i j) : HeightAt W₀ v j := by
  rcases route with ⟨cone,q⟩|⟨n,rfl⟩
  · by_cases ne : y = x
    · subst y
      obtain rfl := a.unique hot.src.words hot.fire.2.2.1
      obtain ⟨_,m⟩ := plus s hot.ord (hot.count p)
      obtain rfl := ShiftRow.single s (hot.count p) q (ShiftRow.up s m hot.ord)
      exact hot.head_height s p m
    obtain ⟨o,_,sz,l⟩ := a
    have cy : Interior f l₀ r x y := ⟨cone,ne⟩
    have lt := Le.up (cy.height s hot.src (hot.member p) sz).2 o l.1
    obtain ⟨_,b⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
    obtain ⟨_,_,d⟩ := hot.tab.words.2 _ _ b
    have sz' := show SizeAt W₀ v _ from ⟨_,b,d⟩
    exact ⟨q.ord o,_,sz',ShiftRow.next s (hot.count p)
      (hot.heated s p (.inl cy) sz sz') q l lt hot.ord⟩
  obtain ⟨o,_,sz,l⟩ := a
  exact ⟨o,_,(hot.cold_size s p (off_cone hot.src ord n)
    (by rintro rfl; exact n hot.fire.root)).mpr sz,l⟩

theorem Burn.peak (p : Image h k y v) (ord : Ordinary l₀ y)
    (a : Peak f i y z) (route : Retain f l₀ r x y k i j) (q : Image h k z w) :
    Peak W₀ j v w := by
  obtain ⟨t,o,r₁⟩ := hot.path s p ord a.1 route.route q
  refine ⟨t,hot.height s q o a.2 ?_⟩
  rcases r₁ with ⟨c,m⟩|n
  · refine .inl ⟨c,?_⟩
    rcases route with ⟨_,l⟩|⟨n,rfl⟩
    · exact l
    rcases m with m|⟨rfl,_,_,p⟩
    · exact m
    exact (n ⟨ord,a.1.trans c.2⟩).elim
  exact .inr n

#print axioms Burn.peak
#print axioms Burn.inserted_peak

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
