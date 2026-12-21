import OneYTruth.WeakTR.PortKinds

/-! N and S retain their own capacities at every tile, including the seams. -/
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

variable (data₀ : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
    (z₀' : Exact (ValueAt f g h t x u) e f') (z₁' : Labels l₀ g e l₁)
include data₀ r₀ z₀' z₁'

omit data₀ z₀' [Nonempty R] in
theorem label_image (m : Image h k i v) : lookup l₁ v z ↔ lookup l₀ i z := by
  obtain ⟨_,l,q⟩ := (r₀.eq _ _ _).mp m
  rcases q with ⟨_,rfl⟩|⟨_,q⟩
  · exact label_at r₀ z₁' (r₀.initial s l)
  exact label_at r₀ z₁' q

omit data₀ z₀' [Nonempty R] in
theorem kind_image (m : Image h k i v) : Kind l₁ v z ↔ Kind l₀ i z := by
  unfold Kind
  exact exists_congr fun _ => label_image s r₀ z₁' m

omit data₀ z₀' [Nonempty R] in
theorem mark_image (m : Image h k i v) : MarkAt l₁ v z ↔ MarkAt l₀ i z := by
  unfold MarkAt
  exact exists_congr fun _ => label_image s r₀ z₁' m

omit z₁' in
theorem Input.size_image (m : Image h k i v) : SizeAt f' v c ↔ SizeAt f i c := by
  obtain ⟨n,l,q⟩ := (r₀.eq _ _ _).mp m
  obtain ⟨w,v₀⟩ := data₀.all _ l
  obtain ⟨_,j₀,c₀⟩ := data₀.words.2 _ _ v₀
  have p : SizeAt f i j₀ := ⟨w,v₀,c₀⟩
  have y : SizeAt f' v j₀ := by
    rcases q with ⟨_,rfl⟩|⟨_,q⟩
    · exact ⟨w,original_word s r₀ z₀' l v₀,c₀⟩
    obtain ⟨_,a₀,u₀⟩ := data₀.build s r₀ n l v₀ c₀
    exact ⟨_,(assembled r₀ z₀' q).mpr u₀,a₀⟩
  constructor
  · exact fun h => y.unique (data₀.hasWords s r₀ z₀') h ▸ p
  exact fun h => p.unique data₀.words h ▸ y

theorem Input.capacity_image (m : Image h k i v) :
    Capacity f' l₁ v c ↔ Capacity f l₀ i c := by
  simp only [Capacity,HeightAt,kind_image s r₀ z₁' m,data₀.size_image s r₀ z₀' m]

theorem Input.targets (w : Within f l₀) : Within f' l₁ := by
  have q := (data₀.actual s r₀ z₀').repeated s
  intro v y i t
  have lift {u₀ z k} (p : Link f i u₀ z) (l : Image h k z y) :
      ∃ c, Capacity f' l₁ y c ∧ Le i c := by
    obtain ⟨_,a,b⟩ := w _ _ _ p
    exact ⟨_,(data₀.capacity_image s r₀ z₀' z₁' l).mpr a,b⟩
  obtain ⟨k,z,n,m,p⟩ := q.all _ _ _ t
  by_cases zz : z = x
  · subst z
    have old (l : Link f i x y) := lift l (r₀.fixed n (data₀.prior _ _ _ l).2)
    rcases q.first _ n _ p with l|⟨_,_,_,_,h⟩
    · exact old ((l _ _).mp t)
    rcases (h _ _).mp t with ⟨_,_,l,r⟩|⟨_,l⟩
    · exact lift l r
    exact old l
  obtain ⟨_,l,r⟩ := (q.same _ n _ _ m zz p _ _).mp t
  exact lift l r

#print axioms Input.targets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
