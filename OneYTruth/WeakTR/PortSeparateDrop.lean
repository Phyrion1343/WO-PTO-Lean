import OneYTruth.WeakTR.PortSeparateCut

/-! Actual moves in the last separate component lift to its own game with the prefix unchanged. -/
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


def RightStep (J : Class₂ A) (x y z : Obj A) :=
  ∃ t, J y t ∧ SumOf x t z

variable {l₀' : Obj A}
variable (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (left : Frame u p₄ W₂ l₀') (lim : Le u e)
    (orig : Preserved p₄ W₂ l₀' u p₁ f' l₁)
include sep src raw left lim orig

variable (last₀ : D i z) (tip₀ : Bare e p₁ l₁ z) {o : Obj A} (free₀ : o ≠ tag₁ A)
include last₀ tip₀ free₀

theorem Separate.delete (q : Erase p₁ f' l₁ z y) (J : Class₂ A) (a : Obj A) :
    RightStep (RunMove J o a) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  have tgt := q.frame s raw tip₀.1.1
  obtain ⟨_,_,_,rfl,w,t,r⟩ := q
  have h := sep.bare s src raw last₀ tip₀
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := src.erase s h.1.1
  refine ⟨_,RunMove.unpack.mpr ⟨fr,src,.inr ⟨_,h,fun b => free₀ b.1,.inl
    (.inl ⟨_,_,_,rfl,p,k,l⟩)⟩⟩,?_⟩
  exact sep.trim s src raw left lim orig last₀ tip₀ p w (Framed.unpack.mp fr)
    (Framed.unpack.mp tgt) k t (.inl ⟨rfl,l⟩) (.inl ⟨rfl,r⟩)

theorem Separate.reset (q : Delta p₁ f' l₁ z m y) (ord : IsOrd m)
    (no : ∀ j t, ¬Link f' j z t) (J : Class₂ A) (a : Obj A) :
    RightStep (RunMove J o a) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  have tgt := q.frame s raw tip₀.1.1
  obtain ⟨_,_,_,rfl,w,t,r⟩ := q
  have h := sep.bare s src raw last₀ tip₀
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := src.delta s h.1.1 m
  refine ⟨_,RunMove.unpack.mpr ⟨fr,src,.inr ⟨_,h,fun b => free₀ b.1,.inl
    (.inr (.inr (.inr ⟨.inl ⟨free₀,?_⟩,_,ord,_,_,_,rfl,p,k,l⟩)))⟩⟩,?_⟩
  · intro j x l
    obtain ⟨_,b⟩ := sep.spine.all _ (src.tree.ord.1 _ h.1.1 _ (src.prior _ _ _ l).2)
    exact no _ _ (((sep.columns src raw).links src raw last₀).mpr ⟨_,l,b⟩)
  exact sep.trim s src raw left lim orig last₀ tip₀ p w (Framed.unpack.mp fr)
    (Framed.unpack.mp tgt) k t (.inr l) (.inr r)

omit tip₀ free₀ orig left in
theorem Separate.exposed (q : Exposed e p₁ l₁ z m) :
    Exposed d p₀ l₀ i m := by
  obtain ⟨⟨w,l,r⟩,x,m',h⟩ := q
  have v := (sep.spine.ends last₀).2
  have n : ¬ mem w u := fun k =>
    sep.suffix.lower last₀ (Le.up (l.2 _ v) (lim.ord raw.tree.ord) k)
  obtain ⟨a,b⟩ := (sep.suffix.cover w l.1).resolve_left n
  have label {j t m} (p : D j t) (k : MarkAt l₁ t m) : MarkAt l₀ j m := by
    obtain ⟨_,_,y⟩ := src.mark (sep.spine.ends p).1
    have e := MarkAt.unique raw.data.single ⟨_,sep.label p y⟩ k
    exact e ▸ (show MarkAt l₀ j _ from ⟨_,y⟩)
  refine ⟨⟨_,sep.spine.last src.tree b l,sep.spine.down s src.tree raw.tree b last₀ r⟩,
    label last₀ x,m',?_⟩
  intro j x k
  obtain ⟨_,p⟩ := sep.spine.all _ (x.inside (sep.spine.ends last₀).1 src.tree.inside)
  exact label p (h _ (sep.spine.up s src.tree raw.tree last₀ p x)
    (by rintro rfl; exact k (sep.spine.inj src.tree.ord p last₀)))

#print axioms Separate.delete
#print axioms Separate.reset
#print axioms Separate.exposed

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
