import OneYTruth.WeakTR.StaticRound

/-! Static price diagrams of any fixed internal price bound admit no infinite run. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

variable {M₀ L₀ : Class₂ A}

def Cost (s : Source.Model true B) (D₀ : Obj A) (M₀ : Class₂ A) (z w : Obj A) :=
  ∃ e u, M₀ z (pair e u) ∧ ValueAt s D₀ e u w

theorem cost_def (D₀ : Obj A) (d : WRel M₀) : WRel (Cost s D₀ M₀) := by
  intro X Γ z w k h
  refine exObj s ?_
  intro Y Δ π m e a
  refine exObj s ?_
  intro Z Θ ρ n u b
  let r := (m.trans n).ground B
  let v := a.comp (n.ground B)
  exact (d (k.comp r) (v.pair b)).and (value_def s (.const _ D₀) v b (h.comp r))

def Cycle (D₀ : Obj A) (M₀ L₀ : Class₂ A) :=
  (∀ z y e u, M₀ z (pair e u) → L₀ z (pair y (num A A.raw.zero)) →
    ∃ f v, M₀ y (pair f v) ∧ Shorter e f u v) ∧
  ∀ i z y e u, M₀ z (pair e u) → L₀ z (pair y (num A (A.raw.S i))) →
    ∃ t f v, M₀ t (pair f v) ∧ L₀ t (pair y (num A i)) ∧ Insert D₀ e f u v

theorem descend (p : WRel M₀) (t : WRel L₀) (r : Cycle D₀ M₀ L₀) (y w : Obj A)
    (i : N) : ∀ z, L₀ z (pair y (num A i)) → Cost s D₀ M₀ z w →
      ∃ a, Cost s D₀ M₀ y a ∧ mem a w := by
  refine numInd s A (p:=fun i => ∀ z, L₀ z (pair y (num A i)) → Cost s D₀ M₀ z w →
    ∃ a, Cost s D₀ M₀ y a ∧ mem a w) ?_ ?_ ?_ i
  · refine allObj s ?_
    intro Y Δ π m z k
    have h := m.num (show Term (one N R O).num id from .inl rfl)
    refine (t k ((Expr.const _ y).pair (Expr.num A h))).imp
      ((cost_def s D₀ (M₀:=M₀) p k (.const _ w)).imp (exObj s ?_))
    intro Z Θ ρ l a b
    exact (cost_def s D₀ (M₀:=M₀) p (.const _ y) b).and (Defined.arithmetic s (b.mem (.const _ w)))
  · rintro z l ⟨e,u,m,d⟩
    obtain ⟨f,v,h,k⟩ := r.1 _ _ _ _ m l
    obtain ⟨a,b,q⟩ := k.decrease s d
    exact ⟨a,⟨f,v,h,b⟩,q⟩
  rintro n ih z l ⟨e,u,m,d⟩
  obtain ⟨t,f,v,h,j,k⟩ := r.2 _ _ _ _ _ m l
  exact ih t j ⟨f,v,h,k.pass s d⟩

theorem terminates (p : WRel M₀) (t : WRel L₀) (r : Cycle D₀ M₀ L₀)
    (j : WRel J) (m : ∀ z y e u, M₀ z (pair e u) → J z y → ∃ i, L₀ z (pair y (num A i)))
    (d : Cost s D₀ M₀ x w) : ¬Play.Bad J x := by
  intro b
  have o : IsOrd w := by obtain ⟨_,_,_,a⟩ := d; exact a.1
  obtain ⟨z,u,h,c,_,l⟩ := Play.least_cost s (S:=Play.Bad J) (D:=Cost s D₀ M₀)
    (Play.Bad.wide s (J:=J) j) (cost_def s D₀ (M₀:=M₀) p) ⟨x,w,b,d,o⟩
  obtain ⟨y,k,v⟩ := Play.Bad.move s h
  obtain ⟨i,a⟩ : ∃ i, L₀ z (pair y (num A i)) := by
    obtain ⟨e,t,g,_⟩ := c
    exact m _ _ _ _ g k
  obtain ⟨q,g,u'⟩ := descend s p t r y u i z a c
  exact l _ _ v g u'

#print axioms descend
#print axioms terminates
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
