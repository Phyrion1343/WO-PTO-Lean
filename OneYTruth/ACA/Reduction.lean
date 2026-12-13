import OneYTruth.ACA.Invert

/-! One cut against a disjunction or a negative atom. Only the proof on
that side is traversed. The progress rule can never be principal on the
side traversed, even when eliminating atomic cuts. -/
namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal

def Form.passive : Form → Prop
  | .lit b _ | .node b _ _ => b = false

variable {R : Nat → Nat → Prop} {k : Nat} {a b : Ordinal.{0}} {Γ Δ : Set Form} {A : Form}

theorem reduce (sm : Small (k+1) A) (pass : A.passive)
    (l : Der R k a (insert A.neg Γ)) (r : Der R k b Δ) (sub : Δ ⊆ insert A Γ) :
    Der R k (a+b) Γ := by
  induction r generalizing Γ with
  | ax x y =>
    have p := (Set.mem_insert_iff.mp (sub x)).resolve_left (by
      intro e; rw [← e] at pass; cases pass)
    rcases Set.mem_insert_iff.mp (sub y) with eq | neg
    · subst A
      exact l.mono le_rfl le_self_add (Set.insert_subset p (Set.Subset.refl _))
    · exact .ax p neg
  | prog p t _ ih =>
    have pos := (Set.mem_insert_iff.mp (sub p)).resolve_left (by
      intro e; rw [← e] at pass; cases pass)
    exact .prog pos (fun i hi => add_lt_add_right (t i hi) a)
      (fun i hi => ih i hi (l.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
        (under_insert sub))
  | conj p t _ ih =>
    have pos := (Set.mem_insert_iff.mp (sub p)).resolve_left (by
      intro e; rw [← e] at pass; cases pass)
    exact .conj pos (fun i hi => add_lt_add_right (t i hi) a)
      (fun i hi => ih i hi (l.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
        (under_insert sub))
  | @disj h S d f i u p hd lt _ ih =>
    have step := ih (Γ := insert (f i) Γ)
      (l.weaken (Set.insert_subset_insert (Set.subset_insert _ _))) (under_insert sub)
    rcases Set.mem_insert_iff.mp (sub p) with e | e
    · subst A
      cases sm with
      | node size =>
        have inv : Der R k a (insert (f i).neg Γ) := by
          apply l.invert (d := d) (f := fun j => (f j).neg) (i := i) _ hd (Set.mem_insert _ _)
          exact Set.insert_subset_insert (Set.subset_insert _ _)
        exact .cut (size i hd) (add_lt_add_right lt a) (lt_of_le_of_lt le_self_add
          (add_lt_add_right lt a)) step inv
    · exact .disj e hd (add_lt_add_right lt a) step
  | cut m x y _ _ il ir =>
    exact .cut m (add_lt_add_right x a) (add_lt_add_right y a)
      (il (l.weaken (Set.insert_subset_insert (Set.subset_insert _ _))) (under_insert sub))
      (ir (l.weaken (Set.insert_subset_insert (Set.subset_insert _ _))) (under_insert sub))

theorem Der.lower (p : Der R (k+1) a Γ) : Der R k (ω ^ a) Γ := by
  induction p with
  | ax x y => exact .ax x y
  | prog x lt _ ih =>
    exact .prog x (fun i hi => (isNormal_opow one_lt_omega0).strictMono (lt i hi)) ih
  | conj x lt _ ih =>
    exact .conj x (fun i hi => (isNormal_opow one_lt_omega0).strictMono (lt i hi)) ih
  | disj x u lt _ ih =>
    exact .disj x u ((isNormal_opow one_lt_omega0).strictMono lt) ih
  | @cut h S A x y s l r _ _ il ir =>
    have xl := (isNormal_opow one_lt_omega0).strictMono l
    have yr := (isNormal_opow one_lt_omega0).strictMono r
    by_cases b : A.passive
    · exact (reduce s b ir il (Set.Subset.refl _)).raise
        (isPrincipal_add_omega0_opow h yr xl).le
    · have pass : A.neg.passive := by
        cases A <;> simp_all [Form.passive,Form.neg]
      rw [← Form.neg_neg A] at il
      exact (reduce s.neg pass il ir (Set.Subset.refl _)).raise
        (isPrincipal_add_omega0_opow h xl yr).le

theorem Der.eliminate {e : Ordinal.{0}} (p : Der R k a Γ) (lt : a < epsilonAbove e) :
    ∃ b < epsilonAbove e, Der R 0 b Γ := by
  induction k generalizing a with
  | zero => exact ⟨_,lt,p⟩
  | succ k ih =>
    exact ih p.lower (((isNormal_opow one_lt_omega0).strictMono lt).trans_eq
      (epsilonAbove_fixed _))

end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.Der.eliminate
