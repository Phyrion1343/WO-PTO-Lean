import OneYTruth.WeakTR.PortWakeIndex

/-! §6.1. Extend a spine at a common absolute suffix. The earlier part may skip arbitrary hidden columns. -/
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

variable (sp : Spine D d p₀ d₀ p₁) (end₀ : D u v)
    (sm : SumScale u r g e) (lg : SumScale v r g' e') (ord : IsOrd r)
include sp end₀ sm lg ord

omit end₀ [Nonempty N] [Nonempty R] in
theorem extend_single : Single (AppendMap D u g g') := by
  have h := offset_suffix s sm
  rintro _ _ _ (⟨m,p⟩|⟨_,p,q⟩) (⟨n,r⟩|⟨_,r,t⟩)
  · exact sp.single p r
  · exact (h.lower r m).elim
  · exact (h.lower p n).elim
  obtain rfl := h.injective ord p r
  exact lg.single q t

theorem extend_spine (o : Preorder (lookup p₀) d)
    (earlier : ∀ i j, mem i u → (lookup p₂ i j ↔ lookup p₀ i j))
    (prior : ∀ i j, mem i v → (lookup p₃ i j ↔ lookup p₁ i j))
    (small : ∀ i y z, Offset g i y → (lookup p₂ y z ↔
      (RootAt p₄ i ∧ lookup p₀ u z) ∨ ∃ j, lookup p₄ i j ∧ Offset g j z))
    (large : ∀ i y z, Offset g' i y → (lookup p₃ y z ↔
      (RootAt p₄ i ∧ lookup p₁ v z) ∨ ∃ j, lookup p₄ i j ∧ Offset g' j z)) :
    Spine (AppendMap D u g g') e p₂ e' p₃ := by
  have lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w) := fun _ _ _ _ a b => sp.lt a b
  have sg := extend_single s sp sm lg ord
  refine ⟨appendMap_low s sp.low _ _ _,sg,fun t => AppendMap.ends sm lg end₀ lt t,
    ?_,fun t q => AppendMap.less sm lg end₀ lt t q,?_⟩
  · intro i n
    rcases (offset_suffix s sm).cover _ n with h|⟨_,p⟩
    · obtain ⟨_,q⟩ := sp.all _ (o.ord.1 _ (sp.ends end₀).1 _ h)
      exact ⟨_,.inl ⟨h,q⟩⟩
    obtain ⟨_,q⟩ := lg.total _ (sm.bound p).1
    exact ⟨_,.inr ⟨_,p,q⟩⟩
  have old {i v z} (p : D i v) (k : Le i u) :
      lookup p₁ v z ↔ ∃ j, lookup p₀ i j ∧ AppendMap D u g g' j z := by
    have m {y} (l : lookup p₀ i y) : mem y u :=
      k.down (member_ord o.ord (sp.ends end₀).1) (o.back (sp.ends p).1 l)
    rw [sp.parent p]
    constructor
    · rintro ⟨_,r,b⟩
      exact ⟨_,r,.inl ⟨m r,b⟩⟩
    rintro ⟨_,r,⟨_,b⟩|⟨_,b,_⟩⟩
    · exact ⟨_,r,b⟩
    exact ((offset_suffix s sm).lower b (m r)).elim
  rintro i v z (⟨k,t⟩|⟨j,t,q⟩)
  · rw [prior _ _ ((sp.lt t end₀).mp k),old t (.inl k)]
    exact exists_congr fun y => and_congr (earlier _ _ k).symm Iff.rfl
  rw [large _ _ _ q,old end₀ (.inr rfl)]
  constructor
  · rintro (⟨r,_,a,b⟩|⟨k,l,n⟩)
    · exact ⟨_,(small _ _ _ t).mpr (.inl ⟨r,a⟩),b⟩
    obtain ⟨_,p⟩ := sm.total _ (lg.bound n).1
    exact ⟨_,(small _ _ _ t).mpr (.inr ⟨_,l,p⟩),.inr ⟨_,p,n⟩⟩
  rintro ⟨y,r,b⟩
  rcases (small _ _ _ t).mp r with ⟨r,k⟩|⟨j,l,n⟩
  · exact .inl ⟨r,_,k,b⟩
  obtain ⟨_,p⟩ := lg.total _ (sm.bound n).1
  obtain rfl := sg b (.inr ⟨_,n,p⟩)
  exact .inr ⟨_,l,p⟩

#print axioms extend_spine

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
