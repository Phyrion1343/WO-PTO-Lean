import OneYTruth.WeakTR.PortHeatMatch

/-! Pay at the same J, using the very same list of independent seams. -/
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

variable (r₀ : AddressMap x u a b g e h) (step₀ : Input f' d x u j a t)
include r₀ step₀

omit r₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.input : Input f d x u j a t :=
  (cmp₀.frame frm).input (by rw [cmp₀.links]; exact step₀.pay) (cmp₀.lists.mpr step₀.cuts)

theorem Aligned.stitch (n : Le k a) (l : mem m j)
    (q : SeamWord f' h x u k m z') :
    ∃ z c, SeamWord f h x u k m z ∧ Word (zero A) c z ∧ Word (zero A) c z' ∧ Facing L z z' := by
  obtain ⟨w',v',y',d',r,b,o,v,u₀,t₀⟩ := q
  obtain ⟨_,p⟩ := (cmp₀.left.2 _ (frm.full.domain r)).exists
  obtain ⟨_,k₀⟩ := (cmp₀.left.2 _ (frm.full.domain b)).exists
  obtain ⟨_,a₀,a₁,g₀⟩ := cmp₀.pair p r
  obtain rfl := word_length a₁ o
  obtain ⟨_,v₀,v₁,s₀⟩ := cmp₀.pair k₀ b
  obtain ⟨_,h₀,t₁⟩ := (cmp₀.input frm step₀).shift s r₀ n (.inr rfl) k₀ v₀
  obtain ⟨_,h₁,t₂⟩ := step₀.shift s r₀ n (.inr rfl) b v₁
  obtain rfl := moved_unique t₂ u₀
  have cmp := s₀.transport cmp₀.off t₁ u₀ (unchanged v₀.finish).single
    (fun _ _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ _ _ _ => ⟨rfl,rfl⟩) v₁
  obtain ⟨_,_,l'⟩ := (Link.address frm.words b).mp step₀.pay
  have l₀ := Le.down (v₁.span l').2 v₁.finish l
  obtain ⟨_,w,m₀⟩ := splice s h₀ a₀ (.inl l₀) v
  obtain ⟨_,w',m₁⟩ := splice s h₁ o (.inl l₀) v
  obtain rfl := m₁.unique t₀
  exact ⟨_,_,⟨_,_,_,_,p,k₀,a₀,v,t₁,m₀⟩,w,w',
    cmp.splice g₀ h₀ h₁ a₀ o (.inl l₀) m₀ t₀⟩

theorem Aligned.column (n : Le k a) (l : mem i u) (p : Column f h t x u k i z)
    (q : Column f' h t x u k i z') :
    ∃ c, Word (zero A) c z ∧ Word (zero A) c z' ∧ Facing L z z' := by
  rcases p with ⟨e,p⟩|⟨b,p⟩ <;> rcases q with ⟨e',q⟩|⟨b',q⟩
  · exact cmp₀.pair p q
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases p with ⟨e,_,w,y⟩|⟨e,_,_,w,c,v⟩ <;> rcases q with ⟨m,_,r,t⟩|⟨m,_,_,r,h,d⟩
  · exact cmp₀.copied s frm r₀ n l w r y t
  · exact (e m).elim
  · exact (m e).elim
  obtain rfl := before_eq w r
  obtain rfl := step₀.cuts.2.2.2 c h
  obtain ⟨_,_,z,p⟩ := cmp₀.stitch s frm r₀ step₀
    (.inl (n.down r₀.count w.1)) (step₀.cuts.at_index c).2.1 d
  obtain rfl := z.unique cmp₀.words v
  exact ⟨_,p⟩

#print axioms Aligned.column
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
