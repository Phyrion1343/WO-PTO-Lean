import OneYTruth.WeakTR.PortCover

/-! Deletion and writing to a bottom parent preserve the retained diagram. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
    (tr : Truncate u p₀ f l₀ p₁ f' l₁)
include frm last₀ tr

omit [Nonempty N] [Nonempty R] in
theorem Truncate.stay : Replica (Stay u) d p₀ f l₀ u p₁ f' l₁ := by
  obtain ⟨a,b,c,y,_⟩ := tr
  have o := member_ord frm.tree.ord last₀
  refine ⟨stay_low s u,fun _ _ _ p q => p.2.symm.trans q.2,?_,?_,?_,?_,?_,?_⟩
  · rintro i _ ⟨l,rfl⟩
    exact ⟨frm.tree.ord.1 _ last₀ _ l,l⟩
  · rintro i _ j ⟨l,rfl⟩ m
    exact ⟨_,⟨o.1 _ l _ m,rfl⟩,m⟩
  · rintro i _ j ⟨l,rfl⟩ m
    exact ⟨_,⟨o.1 _ l _ (frm.tree.back (frm.tree.ord.1 _ last₀ _ l) m),rfl⟩,a.get.mpr ⟨l,m⟩⟩
  · rintro i _ k ⟨l,rfl⟩ m
    exact y _ _ l m
  · rintro i _ k ⟨l,rfl⟩ ⟨w,m,r⟩
    exact ⟨_,b.get.mpr ⟨l,m⟩,r⟩
  rintro i _ j w ⟨l,rfl⟩
  constructor
  · rintro ⟨_,m,r⟩
    have h : Link f j i w := ⟨_,(b.get.mp m).2,r⟩
    exact ⟨_,h,o.1 _ l _ (frm.prior _ _ _ h).2,rfl⟩
  rintro ⟨_,⟨_,m,r⟩,_,rfl⟩
  exact ⟨_,b.get.mpr ⟨l,m⟩,r⟩

theorem Truncate.frame : Frame u p₁ f' l₁ := by
  refine cover_frame s frm (tr.tables s frm last₀) ?_
  intro i m
  refine ⟨i,_,tr.stay s frm last₀,⟨m,rfl⟩,fun p => ⟨tr.2.2.2.2 _ m p.1,?_⟩⟩
  intro z l q
  exact p.2.2.1 _ (frm.tree.ord.1 _ last₀ _ l) (tr.1.get.mp q).2

omit tr in
theorem Erase.frame (q : Erase p₀ f l₀ u z) : Framed z := by
  obtain ⟨_,_,_,rfl,a,b,c⟩ := q
  refine ⟨_,_,_,_,rfl,Truncate.frame s frm last₀ ⟨a,b,c.total (frm.data.restrict frm.tree.ord last₀),?_,?_⟩⟩
  · rintro _ _ m ⟨_,p⟩
    exact ⟨_,c.get.mpr ⟨m,p⟩⟩
  intro i l h
  have z := frm.points _ (frm.tree.ord.1 _ last₀ _ l)
  rcases z with ⟨p,_⟩|⟨p,_⟩|⟨_,_,p,_⟩|e
  · exact (Ordinary.off_exit frm.data.single (.inl p) h rfl).elim
  · exact (Ordinary.off_exit frm.data.single (.inr p) h rfl).elim
  · rcases p.chip with q|q <;> exact (tag₁₂ A (pair_split (q.unique frm.data.single h)).1).elim
  obtain ⟨_,p⟩ := e.2.1
  exact ⟨_,c.get.mpr ⟨l,p⟩⟩

#print axioms Erase.frame
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
