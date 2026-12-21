import OneYTruth.WeakTR.PortMoveSquare

/-! Every sibling word has its original non-real letters, interval endpoints, and corresponding real targets. -/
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
include src raw col

theorem Twin.sibling_words (l : SiblingWords f g h e W₀)
    (r : SiblingWords f' g' h' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (n : lookup W₁ w z) :
    Transport Eq (Twin D g g') y z := by
  obtain ⟨k,i,j,p,q,b⟩ := a₀
  obtain ⟨t,pi,_⟩ := sm.coordinates p
  obtain ⟨_,pj,_⟩ := lg.coordinates q
  obtain ⟨_,x⟩ := src.word pi
  obtain ⟨_,x'⟩ := raw.word pj
  obtain ⟨_,_,f₁⟩ := src.words.2 _ _ x
  obtain ⟨_,_,f₂⟩ := raw.words.2 _ _ x'
  obtain ⟨_,u₀,_,y₀⟩ := l.change s src sm (sm.origin s p) x f₁
  obtain ⟨_,u₁,_,y₁⟩ := r.change s raw lg (lg.origin s q) x' f₂
  obtain rfl := Exact.single l (sibling_maps s src sm) m u₀
  obtain rfl := Exact.single r (sibling_maps s raw lg) n u₁
  exact Twin.shift s sm lg win src raw col (.inr rfl) (.inr rfl) t
    (.inl pi) (.inl pj) b x x' y₀ y₁

omit col in
theorem Twin.sibling_spine (sp : Spine D u p₀ u' p₁)
    (l : SiblingEdges p₀ g h p₂) (r : SiblingEdges p₁ g' h' p₃) :
    Spine (Twin D g g') e p₂ e' p₃ := by
  refine ⟨twin_low s win.low _ _,Twin.single sm lg win,fun v => Twin.ends sm lg v,
    Twin.all sm lg win, fun v w => Twin.lt sm lg win v w,?_⟩
  rintro v w z ⟨k,i,j,p,q,b⟩
  have t := (sm.coordinates p).1
  rw [Encodes.eq r,sibling_iff s raw lg (lg.origin s q)]
  constructor
  · rintro ⟨_,edge,m⟩
    obtain ⟨y,a,c⟩ := (sp.parent b).mp edge
    obtain ⟨_,d⟩ := sm.full t (sp.ends c).1
    refine ⟨_,?_,Twin.copy s sm lg win c d m⟩
    rw [Encodes.eq l]
    exact ⟨_,_,_,p,a,d⟩
  rintro ⟨_,a,m⟩
  rw [Encodes.eq l,sibling_iff s src sm (sm.origin s p)] at a
  obtain ⟨y,r,t⟩ := a
  obtain ⟨y',c⟩ := sp.all _ (src.tree.inside _ _ (sp.ends b).1 r)
  exact ⟨_,(sp.parent b).mpr ⟨_,r,c⟩,Twin.forward s sm lg win c t m⟩

#print axioms Twin.sibling_words
#print axioms Twin.sibling_spine

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
