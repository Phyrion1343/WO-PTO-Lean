import OneY.PairPTO.LowerLast

/-!
# Preserving the candidate search when lowering a column

The old row is a and the row after changing the final column x is b.
The new column is meant to reproduce an earlier endpoint u. The bottom
search may see extra candidates between u and x. Each has value at least
that of u because u lies on the old bottom parent chain. Above the bottom
row, equality of the previous parents gives identical candidate chains.
-/

namespace OneY.PairPTO.Native

open Numeric

variable {a b : Row} {F G : ParentForest} {u x c d : Nat}

theorem parent_ancestors (ux : u ≤ x)
    (h : ∀ p, p < x → F.parent p = G.parent p) (e : F.parent u = G.parent x)
    (p : Nat) : F.Ancestor p u ↔ G.Ancestor p x := by
  constructor
  · intro a
    cases a with
    | direct hp => exact .direct (e.symm.trans hp)
    | step a hp =>
      have lt := F.parent_left hp
      exact .step (ParentForest.ancestor_prefix_forward F G x h a (by omega))
        (e.symm.trans hp)
  · intro a
    cases a with
    | direct hp => exact .direct (e.trans hp)
    | step a hp =>
      exact .step ((ParentForest.ancestor_prefix_iff F G x h (G.parent_left hp)).mpr a)
        (e.trans hp)

theorem row_ancestor_value (path : a.forest.Ancestor c u) :
    0 < a.value c ∧ a.value c < a.value u := by
  induction path with
  | direct hp => exact a.parent_values hp
  | step _ hp ih => exact ⟨ih.1, Nat.lt_trans ih.2 (a.parent_values hp).2⟩

/-- On a restricted row an ancestor is a strict record among all
intervening live candidates. Zero denotes a missing cell. -/
theorem selected_record (sel : ∀ p, a.forest.parent p = restrictedParent F a.value p)
    (path : a.forest.Ancestor c u) :
    F.Ancestor c u ∧ ∀ p, F.Ancestor p u → c < p → 0 < a.value p →
      a.value c < a.value p := by
  induction path with
  | @direct u hp =>
    obtain ⟨anc, _, lv, mx⟩ := (restrictedParent_some_iff _ _ _ _).mp
      ((sel u).symm.trans hp)
    refine ⟨ParentForest.ancestor_of_zeroY anc, ?_⟩
    intro p h cp pp
    by_cases val : a.value p < a.value u
    · have := mx p (ParentForest.ancestor_to_zeroY h) pp val
      omega
    · omega
  | @step r u path hp ih =>
    obtain ⟨anc, _, lv, mx⟩ := (restrictedParent_some_iff _ _ _ _).mp
      ((sel u).symm.trans hp)
    refine ⟨ih.1.trans (ParentForest.ancestor_of_zeroY anc), ?_⟩
    intro p h cp pp
    have cr := (row_ancestor_value path).2
    rcases Nat.lt_trichotomy p r with lt | rfl | gt
    · exact ih.2 p (ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target
        F.parent_left (ParentForest.ancestor_to_zeroY h) anc lt)) cp pp
    · exact cr
    · by_cases val : a.value p < a.value u
      · have := mx p (ParentForest.ancestor_to_zeroY h) pp val
        omega
      · omega

structure Control (a b : Row) (u x : Nat) : Prop where
  le : u ≤ x
  pre : a.AgreesBelow b x
  search : ∃ F G : ParentForest,
    (∀ p, a.forest.parent p = restrictedParent F a.value p) ∧
    b.forest.parent x = restrictedParent G b.value x ∧
    (∀ p, p < u → (F.Ancestor p u ↔ G.Ancestor p x)) ∧
    (∀ p, u ≤ p → G.Ancestor p x → a.value u ≤ a.value p)

theorem Control.bottom {s t : ZeroY.Expr}
    (h : (word s).row.AgreesBelow (word t).row x)
    (anc : (word s).row.forest.Ancestor u x ∨ u = x) :
    Control (word s).row (word t).row u x := by
  have ux : u ≤ x := anc.elim (fun a => Nat.le_of_lt a.lt) Nat.le_of_eq
  have lin : ∀ {p q : Nat}, p < q → linearForest.Ancestor p q :=
    fun lt => ParentForest.ancestor_of_zeroY (ZeroY.linearParent_ancestor_of_lt lt)
  refine ⟨ux, h, linearForest, linearForest, fun _ => rfl, rfl,
    fun p hp => ⟨fun _ => lin (by omega), fun _ => lin hp⟩, ?_⟩
  intro p up a
  have px := a.lt
  rcases Nat.eq_or_lt_of_le up with rfl | lt
  · exact Nat.le_refl _
  have path := anc.resolve_right (by omega)
  exact Nat.le_of_lt ((selected_record (a := (word s).row) (F := linearForest)
    (fun _ => rfl) path).2 p a lt ((word s).positive p))

theorem Control.terminal (h : Control a b u x) (anc : a.forest.Ancestor c u)
    (e : b.value x = a.value c + 1) : b.forest.parent x = some c := by
  obtain ⟨F,G,sel,new,eq,blk⟩ := h.search
  have cu := anc.lt
  have cx := Nat.lt_of_lt_of_le cu h.le
  have pc := h.pre.1 c cx
  obtain ⟨v, lt⟩ := row_ancestor_value anc
  obtain ⟨ha,rc⟩ := selected_record sel anc
  rw [new, restrictedParent_some_iff]
  refine ⟨ParentForest.ancestor_to_zeroY ((eq c cu).mp ha), by omega, by omega, ?_⟩
  intro p hp pos small
  have a' := ParentForest.ancestor_of_zeroY hp
  have bp := h.pre.1 p a'.lt
  by_cases pu : p < u
  · by_cases cp : c < p
    · have := rc p ((eq p pu).mpr a') cp (by omega)
      omega
    · omega
  · have := blk p (by omega) a'
    omega

/-- If the original parent is still eligible it wins again. If no
parent was originally eligible, lowering cannot create one. -/
theorem Control.keep (h : Control a b u x) (le : b.value x ≤ a.value u)
    (live : ∀ p, a.forest.parent u = some p → a.value p < b.value x) :
    a.forest.parent u = b.forest.parent x := by
  obtain ⟨F,G,sel,new,eq,blk⟩ := h.search
  rw [new]
  cases old : a.forest.parent u with
  | none =>
    symm
    rw [restrictedParent_none_iff]
    intro p a' pos
    have bp := h.pre.1 p a'.lt
    by_cases pu : p < u
    · have := (restrictedParent_none_iff F _ u).mp ((sel u).symm.trans old)
        p ((eq p pu).mpr a') (by omega)
      omega
    · have := blk p (by omega) a'
      omega
  | some c =>
    obtain ⟨ha, vc, _, mx⟩ := (restrictedParent_some_iff F _ u c).mp
      ((sel u).symm.trans old)
    have cu := a.forest.parent_left old
    have pc := h.pre.1 c (Nat.lt_of_lt_of_le cu h.le)
    have lv := live c old
    symm
    rw [restrictedParent_some_iff]
    refine ⟨ParentForest.ancestor_to_zeroY ((eq c cu).mp (ParentForest.ancestor_of_zeroY ha)),
      by omega, by omega, ?_⟩
    intro p hp pos small
    have a' := ParentForest.ancestor_of_zeroY hp
    have bp := h.pre.1 p a'.lt
    by_cases pu : p < u
    · exact mx p (ParentForest.ancestor_to_zeroY ((eq p pu).mpr a')) (by omega) (by omega)
    · have := blk p (by omega) a'
      omega

theorem Control.next (h : Control a b u x) (sub : b.value x + d = a.value u)
    (pay : d < a.next.value u) :
    a.forest.parent u = b.forest.parent x ∧ Control a.next b.next u x ∧
      b.next.value x + d = a.next.value u := by
  have keep : a.forest.parent u = b.forest.parent x := by
    apply h.keep (by omega)
    intro p hp
    simp only [Row.next_value, Row.difference, hp] at pay
    omega
  have eq := parent_ancestors h.le h.pre.2 keep
  refine ⟨keep, ⟨h.le, h.pre.next, a.forest, b.forest, fun _ => rfl, rfl,
    fun p _ => eq p, fun p up ha => False.elim (Nat.not_lt_of_ge up ((eq p).mpr ha).lt)⟩, ?_⟩
  simp only [Row.next_value, Row.difference, ← keep] at pay ⊢
  cases hp : a.forest.parent u with
  | none => simp [hp] at pay
  | some p =>
    have bp := h.pre.1 p (Nat.lt_of_lt_of_le (a.forest.parent_left hp) h.le)
    rw [hp] at pay
    simp only [← bp] at pay ⊢
    omega

theorem Control.rows (h : Control a b u x) (sub : b.value x + d = a.value u)
    {r : Nat} (pay : d < (Numeric.rows a r).value u) :
    Control (Numeric.rows a r) (Numeric.rows b r) u x ∧
      (Numeric.rows b r).value x + d = (Numeric.rows a r).value u := by
  induction r with
  | zero => exact ⟨h, sub⟩
  | succ r ih =>
    obtain ⟨g,v⟩ := ih (Nat.lt_of_lt_of_le pay (rows_value_le _ _ _))
    exact (g.next v pay).2

end OneY.PairPTO.Native
