import OneYTruth.WeakTR.PortAlignedHeat

/-! Match hot and unheated letters on both sides of the comparison. -/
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

variable (cmp₀ : Aligned L d f f') (frm : Frame d p₀ f' l₀)
include cmp₀ frm

variable (r₀ : AddressMap x u a b g e h)
include r₀

theorem Aligned.copied (n : Le k a) (l : mem i u) (p : lookup f i w)
    (q : lookup f' i w') (v : Transport Eq (Image h k) w z)
    (t : Transport Eq (Image h k) w' z') :
    ∃ c, Word (zero A) c z ∧ Word (zero A) c z' ∧ Facing L z z' := by
  obtain ⟨_,a,b,y⟩ := cmp₀.pair p q
  have m : OnLetters (Image h k) w' := by
    intro a₀ b₀ x u
    exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
      ⟨_,q,_,_,u,(b.limits u).2.1,.inr rfl⟩).2)
  obtain ⟨_,c,p₀,l⟩ := y.copy s cmp₀.off a b m (image_low s h k) (r₀.single _) t
  obtain rfl := moved_unique p₀ v
  obtain ⟨_,r,g⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    (image_low s h k) (unchanged b.finish).single (r₀.single _) b
  obtain rfl := moved_unique g t
  exact ⟨_,c,t.word b r (unchanged b.finish) (r₀.single _) m,l⟩

variable (fire : Firing d p₀ f' l₀ u x c)
include fire

theorem Aligned.heat_length (n : Le k a) (l : mem i u)
    (p : lookup f i w) (q : lookup f' i w') (v : Warm f' l₀ c x i)
    (t : HeatWord c h k w' z') (r : HeatWord c h k w z) :
    ∃ c, Word (zero A) c z ∧ Word (zero A) c z' ∧ Facing L z z' := by
  obtain ⟨_,b₀,t₀,y,f₀⟩ := cmp₀.heat_word s frm fire r₀ n l p q v t
  obtain rfl := t₀.unique s (n.ord r₀.count) r
  obtain ⟨_,_,g',t',_,_,_,a,u₀,j,b₁⟩ := t
  obtain ⟨_,a',b',_⟩ := cmp₀.pair p q
  obtain rfl := word_length a b'
  have h₀ := (heating_iff s).mp j
  obtain ⟨_,_,q₀,p₀⟩ := h₀.full h₀.pivot.2 (.inr rfl)
  have cut := (h₀.embeds (.inr ⟨_,q₀,p₀⟩)).cutsMap s (raise_low s _ _ _) a.finish
  have m : OnLetters (Image h k) w' := by
    intro a₀ b x u
    exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
      ⟨_,q,_,_,u,(a.limits u).2.1,.inr rfl⟩).2)
  obtain ⟨_,r₁,h₁⟩ := transport s (raise_low s c g' t') (image_low s h k)
    h₀.single (r₀.single _) a
  obtain rfl := moved_unique h₁ b₁
  obtain ⟨z₂,r₂,h₂⟩ := transport s (raise_low s c g' t') (image_low s h k)
    h₀.single (r₀.single _) a'
  have r₃ : HeatWord c h k w z₂ := ⟨_,_,_,_,_,_,_,a',u₀,j,h₂⟩
  obtain rfl := r₃.unique s (n.ord r₀.count) r
  obtain rfl := word_length y (h₂.word a' r₂ cut (r₀.single _) (by
    intro a b x u
    exact r₀.full n (r₀.ord.1 _ l _ ((cmp₀.frame frm).prior _ _ _
      ⟨_,p,_,_,u,(a'.limits u).2.1,.inr rfl⟩).2)))
  exact ⟨_,y,b₁.word a r₁ cut (r₀.single _) m,f₀⟩

#print axioms Aligned.heat_length
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
