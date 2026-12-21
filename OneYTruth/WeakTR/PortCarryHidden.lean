import OneYTruth.WeakTR.PortCarryParcel

/-! Every member of a copied private forest is still hidden at the corresponding visible host. -/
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


variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg
variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
    (wd : CopyWords f' l₁ g' h' x' u' e' W₁)
    (lab : Labels l₁ g' e' l₃ ∨ ∃ m, SiblingData l₁ g' x' m e' l₃)
    (raw : Frame e' p₃ W₁ l₃)
include ed wd lab raw
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (vis : Preorder (lookup p₂) e)
include sm sp vis

theorem CopyWindow.carry (t : D i j) (l : lookup g (pair k i) v)
    (host : lookup g' (pair k j) v') (q : Hidden D p₀ p₁ i z) (n : mem z d')
    (tile : lookup g' (pair k z) w) : Hidden (Twin D g g') p₂ p₃ v w := by
  obtain ⟨_,mk⟩ := pr.raw.mark (pr.spine.ends t).2
  obtain ⟨_,mk'⟩ := pr.vis.mark (pr.spine.ends t).1
  obtain ⟨_,⟨r,r₀,r₁,r₂,r₃,_,src,_,par,hid⟩,_⟩ :=
    (pr.charge t mk mk').resolve_left (fun y => y.2 _ n q)
  have hidden := fun y z a => ((hid z).mp ⟨y,a⟩).2
  have result := cw.parcel s pr lg ed wd lab raw src par hidden t host
  obtain ⟨y,m⟩ := (hid z).mpr ⟨n,q⟩
  refine result.hidden (j:=y) s sp vis raw.tree sm.size ⟨_,_,_,l,host,t⟩ src ?_ ?_
    ⟨z,m,lg.origin s tile⟩
  · rintro a b ⟨o,c,p⟩ _ ⟨_,_,_,_,r,t₀⟩
    obtain rfl := lg.origin_eq s p (lg.origin s r)
    exact (hidden _ _ c).not_visible s pr.spine pr.vis.tree pr.raw.tree t₀
  rintro a b ⟨o,c,p⟩ _ _ ⟨_,_,_,t₀,r,t₁⟩ m
  have t₂ := hidden _ _ c
  have u₀ := (par.ends c).2
  have u₁ := CopyWindow.hidden_tile s pr lg host t t₂ u₀ p
  have u₂ := (sp.parent (show Twin D g g' _ _ from ⟨_,_,_,t₀,r,t₁⟩)).mpr
    ⟨_,m,_,_,_,l,host,t⟩
  exact cw.child_before s pr lg ed t t₂ u₀ host u₁ t₁ r u₂

theorem CopyWindow.place (q : Hidden D p₀ p₁ i z) (n : mem z d')
    (tile : lookup g' (pair k z) w) :
    ∃ v, lookup g (pair k i) v ∧ Hidden (Twin D g g') p₂ p₃ v w := by
  have r := lg.coordinates tile
  have n₀ := (cw.keep s pr q n).2
  obtain ⟨_,l,_⟩ := sm.total r.1 n₀ (r.2.2.imp_right (cw.side s pr q n).mp)
  obtain ⟨_,t,_⟩ := q.1
  obtain ⟨_,b,_⟩ := lg.total r.1 ((cw.block pr).into t n₀)
    ((sm.coordinates l).2.2.imp_right ((cw.block pr).le sm t n₀).mp)
  exact ⟨_,l,cw.carry s pr lg ed wd lab raw sm sp vis t l b q n tile⟩

#print axioms CopyWindow.place

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
