import OneYTruth.OmegaPTO.Bounds
namespace OmegaY.PTO
open Expansion Dynamics Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop}

structure NonemptyLabeling (R : X → X → Prop) where
  label : GeneratedExpr → X → Prop
  lower : ∀ {s x}, label s x → s.val.val ≠ [] → ∀ i, (child s i).val.val ≠ [] →
    ∃ y, label (child s i) y ∧ R y x

theorem rho_empty {s : GeneratedExpr} (e : s.val.val = []) : rho s = 0 := by
  by_contra! h
  have p := pos_of_ne_zero h
  obtain ⟨u,a,t⟩ := below p
  rcases (Dynamics.Path.of_desc t).eq_or_first_step with f|⟨_,q,_⟩
  · exact (ne_of_lt p (a.symm.trans (congrArg rho (Subtype.ext f)))).elim
  · exact q.1 e

theorem NonemptyLabeling.bound [IsWellOrder X R] (d : NonemptyLabeling R)
    {s : GeneratedExpr} {x : X} (l : d.label s x) : rho s ≤ Order.succ (typein R x) := by
  induction x using (IsWellFounded.wf (r:=R)).induction generalizing s with
  | h x ih =>
    by_cases h : s.val.val = []
    · rw [rho_empty h]; exact zero_le
    refine (first_cofinal s h).2 ?_
    rintro _ ⟨i,rfl⟩
    apply Order.succ_le_succ
    by_cases e : (child s i).val.val = []
    · rw [rho_empty e]; exact zero_le
    obtain ⟨y,a,r⟩ := d.lower l h i e
    exact (ih y r a).trans (Order.succ_le_iff.mpr ((typein_lt_typein R).mpr r))

theorem NonemptyLabeling.child_bound [IsWellOrder X R] (d : NonemptyLabeling R)
    {D n : Nat} {E : X} (l : ∃ x, d.label (child (root D) n) x ∧ R x E) :
    rho (child (root D) n) < type R := by
  obtain ⟨x,a,r⟩ := l
  exact ((d.bound a).trans (Order.succ_le_iff.mpr
    ((typein_lt_typein R).mpr r))).trans_lt (typein_lt_type _ _)

end OmegaY.PTO
#print axioms OmegaY.PTO.NonemptyLabeling.child_bound

