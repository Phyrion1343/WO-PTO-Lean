import OneYTruth.WeakTR.PortSliceJoin

/-! The two shapes of the type B answer, according as any formal positions survive on the left. -/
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


theorem Sealed.smallWindow (p : Sealed t a r e h) (hw : Word (zero A) e h)
    (i : mem m a) (u : Front m f) (v : PrivateTail e g) (q : Plug f g h m e z) :
    ∃ g', Window a z m f g' ∧ ∃ b, Uniform a e (privateName t r) b ∧ Join b g g' := by
  obtain ⟨_,_,l,k,j⟩ := p
  obtain ⟨_,v,w⟩ := v
  obtain ⟨_,c,d⟩ := restrict s l.1 u.1.order (.inl i) (.inr rfl)
  obtain ⟨_,t₀,x⟩ := join s c k.1
  have eq := Join.leftCut s j l.1 k.1 hw u.1.order (.inl i) d c x t₀
  obtain ⟨_,w₀,y⟩ := join s u.1 c
  obtain ⟨_,w₁,y₁⟩ := join s w₀ k.1
  obtain ⟨z',_,y₂⟩ := join s w₁ v
  obtain ⟨_,w₃,y₃⟩ := join s k.1 v
  have b : Plug f g h m e z' := ⟨_,_,eq,Join.assoc y y₁ x,y₂⟩
  obtain rfl := q.unique b
  exact ⟨_,⟨i,u,⟨_,w₃,AllPrivate.joined (Uniform.priv k) w y₃⟩,_,l,_,_,d,y,
    Join.assoc y₁ y₂ y₃⟩,_,k,y₃⟩

theorem Sealed.largeFront (p : Sealed t a r e h) (i : Le a m)
    (u : Front m f) (v : PrivateTail e g) (q : Plug f g h m e z) (l : mem m e) :
    ∃ v', Uniform m e (privateName t r) v' ∧ ∃ g', Join v' g g' ∧ Join f g' z ∧ PrivateTail m g' := by
  obtain ⟨_,_,c,k,j⟩ := p
  obtain ⟨_,v,w⟩ := v
  obtain ⟨v',p',t'⟩ := restrict s k.1 i (.inl l) (.inr rfl)
  have u' : Uniform m e (privateName t r) v' := by
    refine ⟨p',?_⟩
    intro x h
    have n := k.2 _ (between k.1.finish i (.inr rfl) h)
    exact ⟨t'.spec.mpr ⟨_,_,n.1,⟨i,.inr rfl,.inr rfl⟩,⟨.inr rfl,.inr rfl,.inl rfl⟩,l⟩,h⟩
  obtain ⟨_,a₀,b₀⟩ := join s u.1 p'
  obtain ⟨z',_,x⟩ := join s a₀ v
  obtain ⟨_,b₁,y⟩ := join s p' v
  have b : Plug f g h m e z' := ⟨_,_,Join.rightCut j c.1 i t',b₀,x⟩
  obtain rfl := q.unique b
  exact ⟨_,u',_,y,Join.assoc b₀ x y,_,b₁,AllPrivate.joined (Uniform.priv u') w y⟩

theorem Substitute.template (p : Sealed t a r e h) (hw : Word (zero A) e h)
    (n : mem (zero A) a) (q : Substitute e w h z) :
    TemplateWord a z ∧ (OpenRoot e w → OpenRoot a z) := by
  rcases q with ⟨v,rfl⟩|⟨m,_,_,v,y⟩
  · exact ⟨.inl v,fun ⟨_,_,k⟩ => (v.no_formal k.arity).elim⟩
  have u := v.2.1
  have a₀ : IsOrd a := by obtain ⟨_,_,k,_⟩ := p; exact k.1.finish
  rcases SetTree.Build.compare _ _ u.1.finish a₀ with k|k
  · obtain ⟨_,l,_⟩ := p.smallWindow s hw k u v.2.2.1 y
    refine ⟨.inr ⟨_,_,_,l⟩,?_⟩
    rintro ⟨_,_,q⟩
    obtain rfl := v.start q
    exact ⟨_,_,l⟩
  have am : Le a m := k.symm.imp id Eq.symm
  have pos := am.down u.1.finish n
  obtain ⟨_,_,_,_,j,d⟩ := p.largeFront s am u v.2.2.1 y v.1
  exact ⟨.inl ⟨_,_,_,pos,u,d,j⟩,fun ⟨_,_,q⟩ =>
    (SetTree.irrefl _ ((v.start q) ▸ pos)).elim⟩

#print axioms Substitute.template

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
