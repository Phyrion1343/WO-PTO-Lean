import OneYTruth.WeakTR.PortHeatRead

/-! Horizontal coherence of retained and inserted tickets, including the overlap between adjacent roots. -/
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

omit tab in
theorem Burn.cross (p : Image h k y v) (ord : Ordinary l₀ y)
    (rt : RouteAt f l₀ r x y k i' j') (edge : Link f i' y z)
    (a : Retain f l₀ r x y k i j) (l : Le j j') :
    Le i i' ∧ Retain f l₀ r x z k i j ∧
      (Adjust f l₀ r x reds r' y k i t w → Adjust f l₀ r x reds r' z k i t w) := by
  have oi := (edge.pos hot.src.words).2
  have up : Le i i' := by
    rcases a with ⟨c,q⟩|⟨n,rfl⟩
    · have u := (rt.resolve_right (fun t => t.1 c)).2
      rcases l with l|rfl
      · exact .inl ((u.lower s (hot.count p) q).mp l)
      exact .inr (Slide.origin s (hot.count p) (.inl q) u)
    obtain rfl := (rt.resolve_left (fun t => n t.1)).2
    exact l
  refine ⟨up,?_⟩
  rcases SetTree.Build.compare _ _ (up.ord oi) hot.ord with low|u
  · obtain rfl := a.route.low hot.ord low
    refine ⟨.low low,fun h => .inr ⟨.inr (.inl low),?_⟩⟩
    exact (h.resolve_left (fun t => opposite (up.ord oi) t.2.1 low)).2
  have eq := heat_boundary hot.src hot.fire ord edge
    (Le.chain (u.symm.imp id Eq.symm) up oi)
  unfold Retain at a ⊢
  unfold Adjust
  rw [← eq]
  exact ⟨a,id⟩

omit tab in
theorem Burn.cross_insert (p : Image h k y v) (ord : Ordinary l₀ y)
    (rt : RouteAt f l₀ r x y k i' j') (edge : Link f i' y z)
    (cy : Cone f l₀ r x y) (a : Insert r k j) (l : Le j j') :
    Cone f l₀ r x z := by
  obtain ⟨_,_,u⟩ := a
  refine (heat_boundary hot.src hot.fire ord edge ?_).mp cy
  rcases SetTree.Build.compare _ _ (edge.pos hot.src.words).2 hot.ord with low|t
  · obtain rfl := rt.low hot.ord low
    exact (SetTree.irrefl _ ((u.le.chain l (member_ord hot.ord low)).up hot.ord low)).elim
  exact t.symm.imp id Eq.symm

theorem Burn.overlap (p : Image h k x v) (q : Image h k' x w)
    (lt : Register.Later k' k) (a : HasPlace W₀ j v) (b : HasPlace W₀ j w)
    (ticket : Tick tickets' v j m t) : Tick tickets' w j m t := by
  obtain ⟨_,u⟩ := plus s hot.ord (hot.count q)
  have l := ((hot.head_place s q u).mp b).2
  rcases SetTree.Build.compare _ _ (b.ord hot.tab.words) hot.ord with low|z
  · obtain ⟨n,d,_,r,g⟩ := (hot.retained s tab p a (.low low)).mp ticket
    obtain rfl := (g.resolve_left (fun y => opposite (b.ord hot.tab.words) y.2.1 low)).2
    exact (hot.retained s tab q b (.low low)).mpr
      ⟨n,d,_,r,.inr ⟨.inr (.inl low),rfl⟩⟩
  have ins := (insert_iff s (hot.count q) u).mpr ⟨z.symm.imp id Eq.symm,l⟩
  obtain ⟨_,n,t⟩ := show Insert r k' j from ins
  have ins' : Insert r k j := ⟨_,(hot.count p).1 _ lt.1 _ n,t⟩
  obtain ⟨f,r,e,_,_,n',u',a',b'⟩ := (hot.fresh s tab p a hot.fire.root ins').mp ticket
  obtain rfl := sum_index s (member_ord (hot.count q) n) (member_ord (hot.count p) n') t u'
  exact (hot.fresh s tab q b hot.fire.root ins).mpr ⟨f,r,e,_,_,n,t,a',b'⟩

#print axioms Burn.cross
#print axioms Burn.overlap

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
