import OneYTruth.WeakTR.PortInstall

/-! An actual forest exists for every syntactically correct answer at a retained port. -/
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
    (tm₀ : Template a d' p₁ f' l₁) (add₀ : SumScale u d' g e)
include frm last₀ tm₀ add₀

omit tm₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem graft_ends : ∀ v w, Graft p₀ p₁ u g v w → mem v e ∧ mem w e := by
  rintro v w (⟨q,k⟩|⟨_,q,h⟩)
  · have j := frm.tree.back (frm.tree.ord.1 _ last₀ _ q) k
    exact ⟨add₀.start.down add₀.ord q,
      add₀.start.down add₀.ord ((member_ord frm.tree.ord last₀).1 _ q _ j)⟩
  refine ⟨(add₀.bound q).2.2,?_⟩
  rcases h with ⟨_,k⟩|⟨_,_,k⟩
  · exact add₀.start.down add₀.ord (frm.tree.back last₀ k)
  exact (add₀.bound k).2.2

omit add₀ in
theorem install (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (v : lookup f u h) (w : Word (zero A) b h) (l : Le a b) :
    ∃ z, Install p₀ f l₀ u a (Diagram d' p₁ f' l₁) z := by
  have m := (omega_ord _).1 _ frm.size _ last₀
  obtain ⟨g,e,q,n⟩ := offset s m tm₀.2.2.1.size
  obtain ⟨_,t,_⟩ := encode_tree s (K:=Graft p₀ p₁ u g)
    (graftEdges_rel s _ _ _ _) (graft_ends frm last₀ q) n cl nums
  obtain ⟨_,_,r⟩ := graph s (D:=CarryData l₀ l₁ u g) (carryData_rel s _ _ _ _)
    (finite_num s n) (carry_map s frm last₀ tm₀ q)
  obtain ⟨_,_,p⟩ := graph s (D:=CarryWord f f' u g a h) (carryWord_rel s _ _ _ _ _ _)
    (finite_num s n) (carry_words s frm last₀ tm₀ q w l)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,tm₀,scale_iff.mpr q,v,rfl,t,r,p⟩

#print axioms install
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
