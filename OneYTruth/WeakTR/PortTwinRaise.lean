import OneYTruth.WeakTR.PortColumnFire

/-! Physical and standalone copies use the same transformation of cuts. -/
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


theorem Heating.equal (m : Heating c d u g t a b w)
    (n : Heating c d u g' t₀ a' b' w') : Raise c g t = Raise c g' t₀ := by
  funext i j
  apply propext
  have aux {i j g t₁ a b d w g' t₂ a' b' w' u : Obj A}
      (m : Heating c d u g t₁ a b w) (n : Heating c d u g' t₂ a' b' w')
      (p : Raise c g t₁ i j) : Raise c g' t₂ i j := by
    rcases p with l|⟨k,p,q⟩
    · exact .inl l
    obtain ⟨x,y⟩ := (m.source _).mp (m.index.domain.domain p)
    obtain ⟨_,_,v,t⟩ := n.full x y
    have e := Heating.agree s m n (.inr ⟨_,p,q⟩) (.inr ⟨_,v,t⟩)
    exact .inr ⟨_,v,e.symm ▸ t⟩
  exact ⟨aux m n,aux n m⟩

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

theorem Twin.hot_seam (n : Le k a) (l : HotSeam c h x k y) (r : HotSeam c h' x' k z) :
    Transport Eq (Twin D g g') y z := by
  obtain ⟨_,_,_,p,q,t,u⟩ := l
  obtain ⟨_,_,_,p',q',t',u'⟩ := r
  obtain rfl := before_eq p p'
  obtain rfl := t.unique s (member_ord (n.ord sm.count) p.1) t'
  have a₀ := Twin.copy s sm lg win win.cut q q'
  intro v
  rw [u' v]
  constructor
  · rintro rfl
    exact ⟨_,(u _).mpr rfl,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inl ⟨_,_,rfl,rfl,a₀⟩⟩
  rintro ⟨_,l,_,_,_,_,_,_,rfl,rfl,rfl,rfl,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj ((u _).mp l)
  have j := h.single (.inl ⟨_,_,rfl,rfl,a₀⟩) (Twin.single sm lg win)
  rw [j]

variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col

variable (limit₀ : mem u d) (limit₀' : mem u' d')
include limit₀ limit₀'

theorem Twin.raise_word (q : Le k a) (p : D i j) (m : mem i u)
    (l : lookup f i w) (r : lookup f' j w') (z₀' : HeatWord c h k w y)
    (z₁' : HeatWord c h' k w' z) : Transport Eq (Twin D g g') y z := by
  obtain ⟨_,_,_,_,_,_,_,v,t,b₀,a₀⟩ := z₀'
  obtain ⟨_,_,_,_,_,_,_,v',t',b₁,a₁⟩ := z₁'
  obtain ⟨_,e,f⟩ := (col.size src raw p).mp ⟨_,l,v⟩
  obtain rfl := raw.full.single r e
  obtain rfl := word_length v' f
  obtain rfl := t.unique s (q.ord sm.count) t'
  rw [Heating.equal s ((heating_iff s).mp b₀) ((heating_iff s).mp b₁)] at a₀
  exact Twin.shift s sm lg win src raw col (.inl limit₀) (.inl limit₀') q
    (.inl m) (.inl (win.into p m)) p l r a₀ a₁

#print axioms Twin.hot_seam
#print axioms Twin.raise_word

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
