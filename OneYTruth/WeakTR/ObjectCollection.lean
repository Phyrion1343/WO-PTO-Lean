import OneYTruth.WeakTR.AllPoints

/-! Collection in the internal hereditarily countable universe, with fixed class parameters. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

theorem cover (d : WRel J) (x : Obj A) (total : ∀ u, mem u x → ∃ v, J u v) :
    ∃ y, ∀ u, mem u x → ∃ v, mem v y ∧ J u v := by
  obtain ⟨⟨g,j⟩,rfl⟩ := SetTree.points x
  let P (i : N) (v : Obj A) := SetTree.Link g i j → J (node g i) v
  have p : WPredicate P := by
    intro X Γ i v a b
    exact (Defined.arithmetic s (SetTree.Def.edge A (Term.const g.rel) a (Term.const j))).imp
      (d (SetTree.node_def _ g _ a).expr b)
  have t (i) : ∃ v, P i v := by
    by_cases h : SetTree.Link g i j
    · obtain ⟨v,k⟩ := total _ (SetTree.mem_node.mpr ⟨i,h,rfl⟩)
      exact ⟨v,fun _ => k⟩
    exact ⟨omega A, fun l => (h l).elim⟩
  obtain ⟨U,r⟩ := pick s (P:=P) p t
  obtain ⟨y,q⟩ := gather s A U
  refine ⟨y,fun u h => ?_⟩
  obtain ⟨i,l,rfl⟩ := SetTree.mem_node.mp h
  obtain ⟨v,n,k⟩ := r i
  exact ⟨v,(q _).mpr ⟨_,n⟩,k l⟩

theorem collect (d : WRel J) (x : Obj A) (total : ∀ u, mem u x → ∃ v, J u v) :
    ∃ y, (∀ u, mem u x → ∃ v, mem v y ∧ J u v) ∧
      (∀ v, mem v y → ∃ u, mem u x ∧ J u v) := by
  obtain ⟨z,t⟩ := cover s (J:=J) d x total
  let P (v : Obj A) := ∃ u, mem u x ∧ J u v
  have p : Wide P := by
    intro X Γ v a
    refine exObj s ?_
    intro Y Δ π m u l
    exact (Defined.arithmetic s (l.mem (.const _ x))).and (d l (a.comp (m.ground B)))
  obtain ⟨y,k⟩ := Wide.separate s (P:=P) p z
  refine ⟨y,?_,fun _ h => ((k _).mp h).2⟩
  intro u h
  obtain ⟨v,a,b⟩ := t u h
  exact ⟨v,(k _).mpr ⟨a,u,h,b⟩,b⟩

theorem image (d : WRel J) (x : Obj A) (total : ∀ u, mem u x → ∃ v, J u v)
    (uniq : ∀ u, mem u x → ∀ v w, J u v → J u w → v = w) :
    ∃ y, ∀ v, mem v y ↔ ∃ u, mem u x ∧ J u v := by
  obtain ⟨y,t,k⟩ := collect s (J:=J) d x total
  refine ⟨y,fun v => ⟨k v,?_⟩⟩
  rintro ⟨u,h,q⟩
  obtain ⟨w,a,b⟩ := t u h
  exact uniq u h _ _ b q ▸ a

#print axioms collect
end Countable
end Inner

end OneY.WeakTR.Source
