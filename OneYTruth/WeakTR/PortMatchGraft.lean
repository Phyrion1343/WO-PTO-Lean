import OneYTruth.WeakTR.PortInstallBuild

/-! A common private answer is installed at exactly the same indices on both sides. -/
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

variable (last₀ : mem u d) (tm₀ : Template a d' p₁ g' l₁) (add₀ : SumScale u d' g e)
    (payer₀ : lookup f u h) (payer₁ : lookup f' u h') (bound₀ : SizeAt f' u b) (le₀ : Le a b)
include last₀ tm₀ add₀ payer₀ payer₁ bound₀ le₀

theorem Aligned.carry (l : GraftWords f' g' u g a h' e W₁) :
    ∃ W₀, GraftWords f g' u g a h e W₀ ∧ Aligned L e W₀ W₁ := by
  obtain ⟨_,m,y,r⟩ := cmp₀.pair payer₀ payer₁
  obtain rfl := SizeAt.unique frm.words ⟨_,payer₁,y⟩ bound₀
  have k := carry_words s (cmp₀.frame frm) last₀ tm₀ add₀ m le₀
  have k' := carry_words s frm last₀ tm₀ add₀ y le₀
  have n := finite_sum s add₀ ((omega_ord _).1 _ frm.size _ last₀) tm₀.2.2.1.size
  obtain ⟨_,_,p⟩ := graph s (D:=CarryWord f g' u g a h) (carryWord_rel s _ _ _ _ _ _)
    (finite_num s n) k
  refine ⟨_,p,cmp₀.off,p.total k,Exact.total l k',?_⟩
  intro i w w' c b
  have o := offset_suffix s add₀
  rcases (p.get.mp c).2 with ⟨a,t⟩|⟨j,_,a,t,z⟩ <;>
    rcases ((Exact.get l).mp b).2 with ⟨v,q⟩|⟨_,_,v,q,z'⟩
  · exact cmp₀.pair t q
  · exact (o.lower v a).elim
  · exact (o.lower a v).elim
  have s₀ := tm₀.2.2.1
  obtain rfl := o.injective s₀.tree.ord a v
  obtain rfl := s₀.full.single t q
  obtain ⟨_,_,h₀⟩ := s₀.words.2 _ _ t
  have x := graft_defined tm₀ add₀ t
  have tmp := (tm₀.2.2.2 _ _ t).1
  obtain ⟨_,l₀,n₀⟩ := bind_word s (offset_low s g) o.single tmp h₀ x m le₀
  obtain ⟨_,l₁,n₁⟩ := bind_word s (offset_low s g) o.single tmp h₀ x y le₀
  obtain rfl := n₀.unique s h₀ z
  obtain rfl := n₁.unique s h₀ z'
  exact ⟨_,l₀,l₁,z.facing s h₀ m y le₀ r z'⟩

#print axioms Aligned.carry
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
