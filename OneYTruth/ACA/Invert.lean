import OneYTruth.ACA.Structural

/-! Height-preserving inversion for a principal conjunction. Subset
hypotheses allow arbitrary contractions in the surrounding context. -/
namespace OneY.PairPTO.ACA
open Ordinal
variable {R : Nat → Nat → Prop} {k : Nat} {h : Ordinal.{0}} {Γ Δ : Set Form}

theorem under_insert {A B : Form} (s : Γ ⊆ insert A Δ) :
    insert B Γ ⊆ insert A (insert B Δ) := by
  rw [Set.insert_comm]
  exact Set.insert_subset_insert s

theorem Der.invert {d : Nat → Prop} {f : Nat → Form} {i : Nat}
    (p : Der R k h Γ) (s : Γ ⊆ insert (.node true d f) Δ) (hi : d i) (mem : f i ∈ Δ) :
    Der R k h Δ := by
  induction p generalizing Δ with
  | ax l r =>
    exact .ax ((Set.mem_insert_iff.mp (s l)).resolve_left (by simp))
      ((Set.mem_insert_iff.mp (s r)).resolve_left (by simp))
  | prog a l _ ih =>
    exact .prog ((Set.mem_insert_iff.mp (s a)).resolve_left (by simp)) l
      (fun j u => ih j u (under_insert s) (Set.mem_insert_of_mem _ mem))
  | disj a u l _ ih =>
    exact .disj ((Set.mem_insert_iff.mp (s a)).resolve_left (by simp)) u l
      (ih (under_insert s) (Set.mem_insert_of_mem _ mem))
  | conj a l _ ih =>
    rcases Set.mem_insert_iff.mp (s a) with e | e
    · cases e
      exact (ih i hi (Set.insert_subset (Set.mem_insert_of_mem _ mem) s) mem).raise (l i hi).le
    · exact .conj e l (fun j u => ih j u (under_insert s) (Set.mem_insert_of_mem _ mem))
  | cut m l r _ _ il ir =>
    exact .cut m l r (il (under_insert s) (Set.mem_insert_of_mem _ mem))
      (ir (under_insert s) (Set.mem_insert_of_mem _ mem))

end OneY.PairPTO.ACA
