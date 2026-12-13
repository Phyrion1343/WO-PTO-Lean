import OneYTruth.ACA.Infinitary

namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal
variable {R : Nat → Nat → Prop} {k j : Nat} {h g : Ordinal.{0}} {Γ Δ : Set Form}

theorem Small.mono {A : Form} (s : Small k A) (l : k ≤ j) : Small j A := by
  induction s generalizing j with
  | lit => cases j with
    | zero => omega
    | succ => exact .lit
  | node a ih => cases j with
    | zero => omega
    | succ => exact .node fun i d => ih i d (by omega)

theorem Small.neg {A : Form} (s : Small k A) : Small k A.neg := by
  induction s with
  | lit => exact .lit
  | node _ ih => exact .node ih

theorem Der.mono (d : Der R k h Γ) (l : k ≤ j) (b : h ≤ g) (s : Γ ⊆ Δ) : Der R j g Δ := by
  induction d generalizing g Δ with
  | ax p n => exact .ax (s p) (s n)
  | prog p t _ ih =>
    exact .prog (s p) (fun i hi => (t i hi).trans_le b)
      (fun i hi => ih i hi le_rfl (Set.insert_subset_insert s))
  | conj p t _ ih =>
    exact .conj (s p) (fun i hi => (t i hi).trans_le b)
      (fun i hi => ih i hi le_rfl (Set.insert_subset_insert s))
  | disj p u t _ ih =>
    exact .disj (s p) u (t.trans_le b) (ih le_rfl (Set.insert_subset_insert s))
  | cut sm x y _ _ il ir =>
    exact .cut (sm.mono l) (x.trans_le b) (y.trans_le b)
      (il le_rfl (Set.insert_subset_insert s)) (ir le_rfl (Set.insert_subset_insert s))

theorem Der.weaken (d : Der R k h Γ) (s : Γ ⊆ Δ) : Der R k h Δ := d.mono le_rfl le_rfl s
theorem Der.raise (d : Der R k h Γ) (l : h ≤ g) : Der R k g Γ := d.mono le_rfl l (Set.Subset.refl _)
theorem Der.promote (d : Der R k h Γ) (l : k ≤ j) : Der R j h Γ := d.mono l le_rfl (Set.Subset.refl _)

private theorem selfDual {n : Nat} {d : Nat → Prop} {f : Nat → Form}
    (ih : ∀ i, d i → Der R 0 ((n : Ordinal.{0}) * 3) {f i,(f i).neg})
    (l : Form.node true d f ∈ Γ) (r : Form.node false d (fun i => (f i).neg) ∈ Γ) :
    Der R 0 (((n+1 : Nat) : Ordinal.{0}) * 3) Γ := by
  have a : Order.succ ((n : Ordinal.{0}) * 3) < ((n+1 : Nat) : Ordinal.{0}) * 3 := by
    rw [Order.succ_eq_add_one, ← Nat.cast_ofNat (R := Ordinal.{0}) (n := 3),
      ← Ordinal.natCast_mul, ← Ordinal.natCast_mul, ← Nat.cast_succ, Nat.cast_lt]
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_lt_add_left (by decide) _
  refine .conj l (fun _ _ => a) fun i hi => ?_
  refine .disj (Set.mem_insert_of_mem _ r) hi (Order.lt_succ _) ((ih i hi).weaken ?_)
  intro B hb
  rcases Set.mem_insert_iff.mp hb with e | e
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (.inl e))
  · exact Set.mem_insert_iff.mpr (.inl (Set.mem_singleton_iff.mp e))

theorem identity (R : Nat → Nat → Prop) {n : Nat} {A : Form} (sm : Small n A) :
    Der R 0 ((n : Ordinal.{0}) * 3) {A,A.neg} := by
  induction sm with
  | @lit k b n => cases b <;> exact .ax (n := n) (by simp [Form.neg]) (by simp [Form.neg])
  | @node k b d f sub ih =>
    cases b with
    | true => exact selfDual ih (by simp) (by simp [Form.neg])
    | false =>
      apply selfDual (d := d) (f := fun i => (f i).neg)
      · intro i hi
        simpa [Set.pair_comm (f i).neg (f i)] using ih i hi
      · simp [Form.neg]
      · simp

end OneY.PairPTO.ACA
