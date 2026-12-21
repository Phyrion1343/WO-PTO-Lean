import OneYTruth.WeakTR.PortLinks

/-! All intermediate chips on the bottom path are copied in the very same tile. -/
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

variable (o₀ : Preorder K d) (ancestry : Ancestral K f)
    (labels : Single (lookup l₀)) (boss : Ordinary l₀ x)
include o₀ ancestry labels boss

omit z₀' z₁' labels boss in
theorem Input.carry (v₀ : lookup g (pair k i) v) (n : i ≠ x) (m : K i y) :
    ∃ w, lookup g (pair k y) w ∧ Bottom K g x u v w := by
  have p := (data₀.prior _ _ _ data₀.pay).1
  obtain ⟨_,l,rfl|q⟩ := r₀.coordinates v₀
  · exact ⟨_,r₀.initial s (r₀.ord.1 _ l _ (o₀.back (o₀.ord.1 _ p _ l) m)),
      _,_,v₀,.inl ⟨.inl rfl,_,m,r₀.initial s (r₀.ord.1 _ l _ (o₀.back (o₀.ord.1 _ p _ l) m))⟩⟩
  exact packet_edge s o₀ r₀ p (ancestry _ _ _ data₀.pay) q l n m v₀

omit z₀' in
theorem Input.carry_chip (v₀ : lookup g (pair k i) v) (p : Belongs K l₀ i y) :
    ∃ w, lookup g (pair k y) w ∧ Belongs (Bottom K g x u) l₁ v w := by
  have n := boss.off_chip labels p.chip
  have tr {i v z} (p : lookup g (pair k i) v) (q : Kind l₀ i z) :=
    (kind_image s r₀ z₁' (r₀.origin s p)).mpr q
  rcases p with ⟨c,q,y⟩|⟨c,j',q,r,u',y⟩
  · obtain ⟨_,l,m⟩ := data₀.carry s r₀ o₀ ancestry v₀ n q
    exact ⟨_,l,.inl ⟨tr v₀ c,m,tr l y⟩⟩
  obtain ⟨_,l,m⟩ := data₀.carry s r₀ o₀ ancestry v₀ n q
  obtain ⟨_,l',m'⟩ := data₀.carry s r₀ o₀ ancestry l (boss.off_chip labels (.inl r)) u'
  exact ⟨_,l',.inr ⟨tr v₀ c,_,m,tr l r,m',tr l' y⟩⟩

omit z₀' in
theorem Input.carry_exit (v₀ : lookup g (pair k i) v) (t₀ : Kind l₀ i (exitT A))
    (p : ViaT K l₀ i y) : ∃ w, lookup g (pair k y) w ∧ ViaT (Bottom K g x u) l₁ v w := by
  obtain ⟨z,a,c,r⟩ := p
  obtain ⟨_,l,m⟩ := data₀.carry s r₀ o₀ ancestry v₀ (boss.off_exit labels t₀) a
  obtain ⟨_,l',q⟩ := data₀.carry_chip s r₀ z₁' o₀ ancestry labels boss l (.inr ⟨c,r⟩)
  have tr := (kind_image s r₀ z₁' (r₀.origin s l)).mpr c
  rcases q with ⟨z',_⟩|⟨_,r'⟩
  · have t := (kind_image s r₀ z₁' (r₀.origin s l)).mp z'
    exact (tag₀₁ A (pair_split (t.unique labels c)).2).elim
  exact ⟨_,l',_,m,tr,r'⟩

#print axioms Input.carry_exit
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
