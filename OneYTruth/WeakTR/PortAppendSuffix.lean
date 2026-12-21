import OneYTruth.WeakTR.PortAppendMap

/-! The suffix following the left summand consists of the retained prefix and the whole issued template. -/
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

variable (sm : SumScale u r g e) (lg : SumScale u' r g' e') (ord : IsOrd r)
    (src : Frame d p₀ f l₀) (col : Columns D d f l₀ d' f' l₁)
    (end₀ : D u u') (lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w))
include sm lg ord src col end₀ lt

omit lt [Nonempty N] [Nonempty R] in
theorem AppendMap.old (m : Le i u) (p : D i j) (v : lookup f i y) (w : lookup f' j z) :
    Transport Eq (AppendMap D u g g') y z := by
  refine Transport.change (col.word p v w) ?_
  intro a b x t l
  obtain ⟨_,_,n⟩ := src.words.2 _ _ v
  have h : Link f b i x := ⟨_,v,_,_,l,(n.limits l).2.1,.inr rfl⟩
  have q := m.down (member_ord src.tree.ord (col.ends end₀).1) (src.prior _ _ _ h).2
  refine ⟨fun k => .inl ⟨q,k⟩,?_⟩
  intro k
  obtain ⟨_,u₁⟩ := col.all _ (src.tree.ord.1 _ (col.ends end₀).1 _ q)
  exact AppendMap.single s sm lg ord col (.inl ⟨q,u₁⟩) k ▸ u₁

omit lt in
theorem AppendMap.suffix (raw : IsOrd d') (sf : Suffix D b d d') (before : Le b u') :
    Suffix (AppendMap D u g g') b e e' := by
  have lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w) := fun _ _ _ _ a b => sf.lt a b
  refine ⟨appendMap_low s sf.low _ _ _,AppendMap.single s sm lg ord col,
    fun h => AppendMap.ends sm lg end₀ lt h,AppendMap.all s sm lg src col end₀,
    ?_,?_,fun p q => AppendMap.less sm lg end₀ lt p q⟩
  · rintro _ _ (⟨_,p⟩|⟨_,_,q⟩)
    · exact sf.lower p
    exact fun n => (offset_suffix s lg).lower q (before.down (lg.start.ord lg.ord) n)
  intro j h
  rcases (offset_suffix s lg).cover j h with n|⟨_,t⟩
  · rcases sf.cover _ (raw.1 _ (col.ends end₀).2 _ n) with y|⟨_,p⟩
    · exact .inl y
    exact .inr ⟨_,.inl ⟨(sf.lt p end₀).mpr n,p⟩⟩
  obtain ⟨_,v⟩ := sm.total _ (lg.bound t).1
  exact .inr ⟨_,.inr ⟨_,v,t⟩⟩

#print axioms AppendMap.suffix

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
