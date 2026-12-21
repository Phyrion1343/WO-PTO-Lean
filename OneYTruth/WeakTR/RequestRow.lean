import OneYTruth.WeakTR.AnswerAt

/-! Local recursion on the price. Both price and sender of an edge below d are bounded by d. -/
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

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

theorem row_def (a : Family B Γ H) (b : Family B Γ E)
    (u : Shown B Γ p) (v : Shown B Γ q) (r : Shown B Γ l) :
    Defined B Γ (fun z => M.row (H z) (p z) (E z) (q z) (l z)) := by
  refine (Defined.arithmetic s (r.mem u)).and
    (((Defined.arithmetic s (v.mem r)).or (Defined.arithmetic s (v.eq r))).and
      ((allObj s ?_).and (M.agrees_def s (H:=H) (E:=E) a b u v r)))
  intro Y Δ π m i k
  exact (Defined.arithmetic s (k.mem (v.comp (m.ground B)))).imp
    (b m k (r.comp (m.ground B)))

theorem low_row (a : WRel J) (d : Obj A) : LowClause (M.row J d) := by
  intro X Γ E q l k u v
  exact M.row_def s (H:=fun _ => J) (E:=E) (fun _ i j => a i j) k (.const _ d) u v

def sheet (J : Class₂ A) (d g : Obj A) :=
  Satisfies (M.row J d) d (read g)

theorem sheet_def (a : Family B Γ H) (u : Shown B Γ p) (v : Shown B Γ q) :
    Defined B Γ (fun z => M.sheet (H z) (p z) (q z)) := by
  refine allObj s ?_
  intro Y Δ π m i k
  refine (Defined.arithmetic s (k.mem (u.comp (m.ground B)))).imp (allObj s ?_)
  intro Z Θ ρ n x e
  let r := m.trans n
  let g := r.ground B
  let w := v.comp g
  let t := k.comp (n.ground B)
  exact (Defined.arithmetic s (w.entry t e)).iff
    (M.row_def s (H:=H ∘ (π ∘ ρ)) (E:=fun z => prior (read (q (π (ρ z)))) (i (ρ z)))
      (Spacing.reindex (G:=H) a r) (history_def s w t) (u.comp g) t e)

theorem sheet_exists (p : WRel J) (o : IsOrd d) : ∃ g, M.sheet J d g := by
  refine dense s (Φ:=M.row J d) (M.low_row s (J:=J) p d) ?_ o
  intro a _ K _ e
  exact ⟨d,fun i m x l => ((e i m x).mp l).1⟩

def record : Clause A := fun J d v =>
  ∃ g, M.sheet J d g ∧ ∃ q x, v = pair q x ∧ mem q d ∧ mem x d ∧ read g q x

theorem low_record : LowClause M.record := by
  intro X Γ H d v a u k
  refine exObj s ?_
  intro Y Δ π m g t
  refine (M.sheet_def s (H:=H ∘ π) (Spacing.reindex (G:=H) a m)
    (u.comp (m.ground B)) t).and (exObj s ?_)
  intro Z Θ ρ n q l
  refine exObj s ?_
  intro T Ξ σ r x b
  let f := n.trans r
  let c := (m.trans f).ground B
  let i := l.comp (r.ground B)
  exact (Defined.arithmetic s ((k.comp c).eq (i.pair b))).and
    ((Defined.arithmetic s (i.mem (u.comp c))).and
      ((Defined.arithmetic s (b.mem (u.comp c))).and
        (Defined.arithmetic s ((t.comp (f.ground B)).entry i b))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem small : Small M.record := by
  intro a o J _ e
  obtain ⟨b,h⟩ := SetTree.product_bound a a
  refine ⟨b,?_⟩
  intro d l x t
  obtain ⟨_,_,_,_,rfl,m,n,_⟩ := (e d l x).mp t
  exact h _ _ (o.1 _ l _ m) (o.1 _ l _ n)

#print axioms low_record
#print axioms small
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
