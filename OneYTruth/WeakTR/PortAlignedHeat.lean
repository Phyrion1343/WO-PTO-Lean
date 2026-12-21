import OneYTruth.WeakTR.PortAligned

/-! Only real edges enter the heat test. Non-real replacements do not change the cone. -/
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

omit frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.tight (h : Tight f' l₀ c x i) : Tight f l₀ c x i := by
  refine ⟨h.1,?_⟩
  intro y w j z p l q
  obtain ⟨_,t⟩ := (cmp₀.right.2 _ (cmp₀.left.domain p)).exists
  obtain ⟨_,a,b,v⟩ := cmp₀.pair p t
  obtain ⟨_,_,l⟩ := l
  obtain ⟨_,w'⟩ := b.find (a.span l)
  obtain ⟨_,rfl,g⟩ := h.2 y _ _ _ t w' q
  have u := (v.address cmp₀.off a b).mpr w'
  exact ⟨_,a.unique ⟨_,_,l⟩ u,by unfold Cone; rw [cmp₀.links]; exact g⟩

omit frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.firing (h : Firing d p₀ f' l₀ u x c) : Firing d p₀ f l₀ u x c := by
  refine ⟨h.1,h.2.1,by rw [cmp₀.heights]; exact h.2.2.1,?_,?_⟩
  · intro i k
    apply cmp₀.tight
    apply h.2.2.2.1
    unfold Cone at k
    rw [cmp₀.links] at k
    exact k
  unfold Cone
  rw [cmp₀.links]
  exact h.2.2.2.2

variable (fire : Firing d p₀ f' l₀ u x c) (r₀ : AddressMap x u a b g e h)
include fire r₀

theorem Aligned.heat_word (n : Le k a) (l : mem i u)
    (p : lookup f i w) (q : lookup f' i w') (v : Warm f' l₀ c x i)
    (t : HeatWord c h k w' z') :
    ∃ z e, HeatWord c h k w z ∧ Word (zero A) e z ∧ Facing L z z' := by
  obtain ⟨_,u',g',t',_,_,_,m,y,j,r⟩ := t
  obtain ⟨_,v₀,v₁,l₀⟩ := cmp₀.pair p q
  obtain rfl := word_length v₁ m
  have h₀ := (heating_iff s).mp j
  obtain ⟨_,_,q₀,p₀⟩ := h₀.full h₀.pivot.2 (.inr rfl)
  have a : OnLetters (Image h k) w' := by
    intro a b x u
    exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
      ⟨_,q,_,_,u,(m.limits u).2.1,.inr rfl⟩).2)
  have g₀ := v.real frm fire (frm.tree.ord.1 _ fire.1.1.1 _ l) q
  obtain ⟨_,word₀,s₀,k₀⟩ := l₀.hot s cmp₀.off v₀ m a (image_low s h k) (r₀.single _)
    g₀ h₀ (.inr ⟨_,q₀,p₀⟩) r
  exact ⟨_,_,⟨_,_,_,_,_,_,_,v₀,y,j,s₀⟩,word₀,k₀⟩

#print axioms Aligned.firing
#print axioms Aligned.heat_word
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
