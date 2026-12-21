import OneYTruth.WeakTR.PortTwinWords

/-! Pull back actual sibling marks, including independently lowered marks in different copies. -/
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

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

variable (src : Frame u p₀ f l₀) (raw : Frame u' p₁ f' l₁)
    (col : Columns D u f l₀ u' f' l₁)
    (data₁ : SiblingData l₁ g' x' m e' l₃)
include src raw col data₁

def BackLabel (D : Class₂ A) (l i z : Obj A) := ∃ j, D i j ∧ lookup l j z

omit src raw col data₁ sm lg win in
theorem backLabel_low (k : WRel D) (l : Obj A) : WRel (BackLabel D l) := by
  intro X Γ i z v w
  refine exObj s ?_
  intro Y Δ π m j a
  exact (k (v.comp (m.ground B)) a).and
    (Defined.arithmetic s ((Expr.const _ l).entry a (w.comp (m.ground B))))

omit src raw col in
theorem Twin.pull_data :
    ∃ l, Total l e ∧ ∀ v w z, Twin D g g' v w → (lookup l v z ↔ lookup l₃ w z) := by
  have k := Twin.single sm lg win
  have t : MapOn (BackLabel (Twin D g g') l₃) e := by
    intro i n
    obtain ⟨w,p⟩ := Twin.all sm lg win i n
    obtain ⟨_,h⟩ := (data₁.1.2 _ (Twin.ends sm lg p).2).exists
    refine ⟨_,⟨w,p,h⟩,?_⟩
    rintro _ ⟨_,v,l⟩
    obtain rfl := k p v
    exact data₁.1.single l h
  obtain ⟨l,_,q⟩ := graph s (D:=BackLabel (Twin D g g') l₃)
    (backLabel_low s (twin_low s win.low _ _) _) (finite_num s sm.size) t
  refine ⟨_,q.total t,?_⟩
  intro i w z p
  rw [q.get]
  constructor
  · rintro ⟨_,_,v,h⟩
    obtain rfl := k p v
    exact h
  exact fun h => ⟨(Twin.ends sm lg p).1,_,p,h⟩

omit src in
theorem Twin.sibling_data (same : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z) :
    ∃ l, SiblingData l₀ g x m e l ∧ ∀ v w z, Twin D g g' v w → lookup l v z → lookup l₃ w z := by
  obtain ⟨l,p,q⟩ := Twin.pull_data s sm lg win data₁
  refine ⟨_,⟨p,?_⟩,fun _ _ _ a => (q _ _ _ a).mp⟩
  intro v z a
  obtain ⟨w,b⟩ := Twin.all sm lg win _ (p.domain a)
  have y := (q _ _ _ b).mp a
  obtain ⟨k,i,j,t,r,c⟩ := b
  obtain ⟨_,_,h,l⟩ := data₁.label s lg (lg.origin s r) y
  obtain ⟨_,d⟩ := col.kind c ⟨_,h⟩
  have n := (sm.coordinates t).2.1
  refine ⟨_,_,_,_,t,d,?_⟩
  rcases l with ⟨v,rfl⟩|⟨rfl,v,m₀,rfl⟩
  · obtain ⟨_,rfl⟩ := pair_split (raw.data.single h (same _ _ _ c d))
    exact .inl ⟨fun eq => v (win.single (eq ▸ c) win.cut),rfl⟩
  exact .inr ⟨win.injective sm c win.cut n sm.first,_,m₀,rfl⟩

#print axioms Twin.sibling_data

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
