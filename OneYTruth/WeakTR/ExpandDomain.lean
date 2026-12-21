import OneYTruth.WeakTR.ObjectSequence

/-! Close a domain under witnesses for a fixed relation. A step also includes the preceding domain and closes under adjunction. -/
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

theorem closed_def (h : Shown B Γ p) : Defined B Γ (fun i => SetTree.Closed (p i)) := by
  let D (v : Obj A) := SetTree.Build.Trans v ∧ mem (num A A.raw.zero) v ∧
    ∀ a x, mem a v → mem x v → ∃ y, mem y v ∧ SetTree.Adjoin a x y
  have d : Defined B Γ (fun i => D (p i)) := by
    refine (Defined.arithmetic s h.transitive).and
      ((Defined.arithmetic s ((Expr.const _ _).mem h)).and (allObj s ?_))
    intro Y Δ π m a l
    refine allObj s ?_
    intro Z Θ ρ n x k
    let w := h.comp ((m.trans n).ground B)
    refine (Defined.arithmetic s ((l.comp (n.ground B)).mem w)).imp
      ((Defined.arithmetic s (k.mem w)).imp (exObj s ?_))
    intro W Ξ σ u y r
    exact (Defined.arithmetic s (r.mem (w.comp (u.ground B)))).and
      (Defined.arithmetic s (adjoin_def (l.comp ((n.trans u).ground B)) (k.comp (u.ground B)) r))
  exact d.congr fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

def Extends (J : Obj A → Obj A → Prop) (a b : Obj A) :=
  SetTree.Closed b ∧ mem a b ∧ ∀ x, mem x a → (∃ y, J x y) → ∃ y, mem y b ∧ J x y

theorem extends_def (d : WRel J) : WRel (Extends J) := by
  intro X Γ a b l k
  refine (closed_def s k).and ((Defined.arithmetic s (l.mem k)).and (allObj s ?_))
  intro Y Δ π m x r
  refine (Defined.arithmetic s (r.mem (l.comp (m.ground B)))).imp
    ((exObj s ?_).imp (exObj s ?_))
  · intro Z Θ ρ n y t
    exact d (r.comp (n.ground B)) t
  intro Z Θ ρ n y t
  exact (Defined.arithmetic s (t.mem (k.comp ((m.trans n).ground B)))).and (d (r.comp (n.ground B)) t)

theorem enlarge (d : WRel J) (x : Obj A) : ∃ y, Extends J x y := by
  let P (u v : Obj A) := (∃ w, J u w) → J u v
  have p : WRel P := by
    intro X Γ u v a b
    refine (exObj s ?_).imp (d a b)
    intro Y Δ π m w t
    exact d (a.comp (m.ground B)) t
  have t (u) (_ : mem u x) : ∃ v, P u v := by
    by_cases a : ∃ w, J u w
    · obtain ⟨v,k⟩ := a
      exact ⟨v,fun _ => k⟩
    exact ⟨x,fun b => (a b).elim⟩
  obtain ⟨z,l⟩ := cover s (J:=P) p x t
  obtain ⟨b,m,k⟩ := SetTree.closed (SetTree.double x z)
  have a := k.trans _ m _ ((SetTree.mem_double _ _ _).mpr (.inl rfl))
  have c := k.trans _ m _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))
  refine ⟨b,k,a,fun u h r => ?_⟩
  obtain ⟨v,w,q⟩ := l u h
  exact ⟨v,k.trans _ c _ w,q r⟩

#print axioms enlarge
end Countable
end Inner

end OneY.WeakTR.Source
