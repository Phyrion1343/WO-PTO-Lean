import OneYTruth.WeakTR.PortRootChoose

/-! The chosen sibling stays inside the frozen scene. Deleting the only root cannot have a bad continuation. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem no_bad_erase (p : Erase p₀ f l₀ (zero A) y) (bad : Bad (SimplePlay J b) y) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := p
  exact no_empty_play bad

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SimplePlay.nonroot (frm : Frame e p₁ f' l₁) (m : mem v e)
    (q : BareMove (tag₂ A) e p₁ f' l₁ v y ∨ Act J (tag₂ A) b p₁ f' l₁ v y)
    (bad : Bad (SimplePlay J b) y) : v ≠ zero A := by
  rintro rfl
  have nil : ∀ i x, ¬ Link f' i (zero A) x := fun _ _ l => SetTree.zero _ _ (frm.prior _ _ _ l).2
  rcases q with (q|⟨_,_,_,_,_,p,_⟩|⟨_,_,p,_⟩|⟨_,_,_,q⟩)|⟨a,_⟩
  · exact no_bad_erase q bad
  · exact nil _ _ p
  · exact nil _ _ (p.payment frm)
  · exact no_bad_erase (frm.no_parent m (frm.tree.empty m) q) bad
  obtain ⟨_,_,l⟩ := a.resolve_left (tag₀₂ A).symm
  exact nil _ _ l

theorem Divide.single_scene (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (src : Frame d p₀ f l₀) (inside : mem (Diagram d p₀ f l₀) scene)
    (q : Divide d p₀ f l₀ x m (zero A) z) : mem z scene := by
  obtain ⟨d₀,p₀',f₀,l₀'⟩ := state_data cl inside
  obtain ⟨ex,_,_,_,_,_,_,_,rfl,t,ed,wd,lab⟩ := q
  have r₀ := (packed_iff s).mp t
  obtain rfl := one_range s r₀
  have v := sibling_frame s src ex r₀ wd lab ed
  have b := Exact.unique wd (one_words s r₀ src)
  refine cl.pair d₀ (cl.pair (v.parents_in_scene s cl nums)
    (cl.pair (b.symm ▸ f₀) (v.data.in_scene s cl nums v.size ?_)))
  intro i z p
  obtain ⟨_,_,_,_,_,k,h⟩ := lab.2 _ _ p
  have u := (in_graph cl l₀' k).2
  rcases h with ⟨_,rfl⟩|⟨_,_,g,rfl⟩
  · exact u
  obtain ⟨_,m'⟩ := ex.2.1
  exact cl.pair (parts cl u).1 (cl.trans _ (parts cl (in_graph cl l₀' m').2).2 _ g)

#print axioms SimplePlay.nonroot
#print axioms Divide.single_scene

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
