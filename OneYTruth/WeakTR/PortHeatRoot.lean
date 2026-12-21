import OneYTruth.WeakTR.PortHeatLinks

/-! The height of the root of copy k is c+k. All its links go to the preceding root, without requiring an immediate predecessor of any other row. -/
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


theorem Burn.head (p : Image h k x v) (l : Register.Later k' k) (q : Image h k' x w)
    (m : Plus r k' i) : SizeAt W₀ v i ∧ Owned W₀ v w i := by
  obtain ⟨_,t⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  have pos := Le.up (at_zero (member_ord (hot.count p) l.1)).symm (hot.count p) l.1
  obtain ⟨_,w₀,_,a,b,c,z⟩ := hot.seam p pos t
  obtain rfl := before_eq a l
  obtain rfl := hot.map.single _ b q
  obtain rfl := c.unique s (member_ord (hot.count p) a.1) m
  obtain ⟨_,y,h₀,d⟩ := constant c.ord (c.le.down c.ord hot.positive) (Addr w₀)
  obtain rfl := SetTree.ext (fun x => (z x).trans (d x).symm)
  exact ⟨⟨_,t,y⟩,filled hot.tab.full t ⟨y,h₀⟩⟩

theorem Burn.head_height (p : Image h k x v) (m : Plus r k i) : HeightAt W₀ v i := by
  rcases at_zero (hot.count p) with rfl|n
  · obtain rfl := m.zero_right
    obtain ⟨o,_,⟨_,q,a⟩,l⟩ := hot.fire.2.2.1
    exact ⟨o,_,⟨_,(hot.fixed s p q (.inl rfl)).2,a⟩,l⟩
  have lk := ((hot.map.eq _ _ _).mp p).1
  obtain ⟨_,l⟩ := precedes (lk.up (omega_ord _) hot.map.copies) n
  obtain ⟨_,q⟩ := hot.map.full (.inl (lk.down hot.map.count l.1)) hot.map.first
  obtain ⟨_,a⟩ := plus s hot.ord (member_ord (hot.count p) l.1)
  exact ⟨m.ord,_,(hot.head s p l q a).1,a.next s m l (hot.count p)⟩

theorem Burn.head_place (p : Image h k x v) (m : Plus r k i) :
    HasPlace W₀ j v ↔ mem (zero A) j ∧ mem j i := by
  obtain ⟨o,_,sz,l⟩ := hot.head_height s p m
  exact ⟨fun h => ⟨h.pos hot.tab.words,Le.up (h.span hot.tab.words sz).2 o l.1⟩,
    fun h => SizeAt.place sz ⟨h.1,l.2 _ h.2⟩⟩

theorem Burn.head_down (p : Image h k x v) (l : Register.Later k' k)
    (q : Image h k' x w) (pos : mem (zero A) i) (m : Plus r k j) (lt : mem i j) :
    Link W₀ i v w := by
  obtain ⟨_,a⟩ := plus s hot.ord (member_ord (hot.count p) l.1)
  have t := a.next s m l (hot.count p)
  exact ((hot.head s p l q a).2 _ _).mpr ⟨⟨pos,t.2 _ lt⟩,rfl⟩

theorem Burn.head_path (p : Image h k x v) (q : Image h k' x w)
    (l : Le k' k) (a : Plus r k' j) (pos : mem (zero A) i) (le : Le i j) :
    Trace (Link W₀ i) v w := by
  let Q k := Le k' k → Le k c → ∀ v, Image h k x v → Trace (Link W₀ i) v w
  have low : Wide Q := by
    intro X Γ k h₀
    refine (le_def s (.const _ _) h₀).imp ((le_def s h₀ (.const _ _)).imp (allObj s ?_))
    intro Y Δ π m v z
    exact (Defined.arithmetic s ((Expr.const _ h).entry
      ((h₀.comp (m.ground B)).pair (.const _ x)) z)).imp
      (trace_link_def s (.const _ _) (.const _ _) z (.const _ _))
  have all : ∀ k, Q k := by
    refine Wide.induct s (P:=Q) low ?_
    rintro k ih (t|rfl) n v u
    · have ok := n.ord hot.map.count
      have nk := Le.up (at_zero (member_ord ok t)).symm ok t
      obtain ⟨k₁,b⟩ := precedes (n.up (omega_ord _) hot.map.copies) nk
      have m : Le k₁ c := .inl (n.down hot.map.count b.1)
      obtain ⟨_,y⟩ := hot.map.full m hot.map.first
      obtain ⟨_,a'⟩ := plus s hot.ord ok
      have z := hot.head_down s u b y pos a' (le.up a'.ord (sum_lt s ok a a' t))
      exact (Trace.edge z).trans (ih _ b.1 (b.2 _ t) m _ y)
    exact hot.map.single _ q u ▸ Trace.refl _ _
  exact all _ l ((hot.map.eq _ _ _).mp p).1 _ p

#print axioms Burn.head_path

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
