import OneY.PairPTO.NativeControl

/-!
# Realizing an internal payment by a genuine right endpoint

This is the internal-endpoint construction in §2(c) of the geometric
argument. The terminal value is chosen once. Its deficit propagates
through every selected row and every lower extraction layer.
-/

namespace OneY.PairPTO.Native

open Numeric

variable {a b : RootedRow} {u x c d i k j : Nat}

structure Tip (a b : RootedRow) (u x : Nat) : Prop where
  le : u ≤ x
  pre : a.row.AgreesBelow b.row x
  height : Numeric.height a.row u = Numeric.height b.row x
  parents : ∀ q, (rows a.row q).forest.parent u = (rows b.row q).forest.parent x

theorem Tip.anc (h : Tip a b u x) (q p : Nat) :
    (rows a.row q).forest.Ancestor p u ↔ (rows b.row q).forest.Ancestor p x :=
  parent_ancestors h.le (h.pre.rows q).2 (h.parents q) p

theorem Tip.top (h : Tip a b u x) (p : Nat) :
    (mountain a.row a.positive).topForest.Ancestor p u ↔
      (mountain b.row b.positive).topForest.Ancestor p x := by
  have spec (r : RootedRow) (t : Nat) :
      (mountain r.row r.positive).topForest.Ancestor p t ↔
        (rows r.row (Numeric.height r.row p)).forest.Ancestor p t := by
    let M := mountain r.row r.positive
    change M.topForest.Ancestor p t ↔ (M.row (M.height p)).Ancestor p t
    rw [M.topForest_ancestor_iff, M.rootAt_eq_iff_path (r := M.height p) rfl]
    constructor
    · rintro ⟨lt, path | rfl⟩
      · exact path
      · omega
    · exact fun path => ⟨(ancestor_bounds M path).2, Or.inl path⟩
  rw [spec, spec]
  by_cases px : p < x
  · rw [h.pre.height px]
    exact h.anc _ _
  · exact ⟨fun e => False.elim (px (Nat.lt_of_lt_of_le e.lt h.le)),
      fun e => False.elim (px e.lt)⟩

theorem Control.tip (h : Control a.row b.row u x) (sub : b.row.value x + d = a.row.value u)
    (pay : d < topValue a.row u) : Tip a b u x ∧ topValue b.row x + d = topValue a.row u := by
  let t := height a.row u
  have paid : d < (Numeric.rows a.row t).value u := pay
  obtain ⟨g,v⟩ := h.rows sub paid
  have stop : (Numeric.rows a.row t).forest.parent u = none := top_parent_none _ (a.positive u)
  have stop' : (Numeric.rows b.row t).forest.parent x = none := by
    rw [← g.keep (by omega) (fun p e => by rw [stop] at e; contradiction)]
    exact stop
  have ht : t = height b.row x := by
    have hi := ((mountain b.row b.positive).parent_none_iff t x).mp stop'
    change height b.row x ≤ t at hi
    have lo := (live_iff_le_height b.row (b.positive x) t).mp (by omega)
    omega
  refine ⟨⟨h.le, h.pre, ht, ?_⟩, ?_⟩
  · intro q
    by_cases lt : q < t
    · have prev := Nat.lt_of_lt_of_le paid
        (rows_value_antitone a.row (show q ≤ t by omega) u)
      obtain ⟨f, w⟩ := h.rows sub prev
      exact (f.next w (Nat.lt_of_lt_of_le paid
        (rows_value_antitone a.row (show q + 1 ≤ t by omega) u))).1
    · have left := ((mountain a.row a.positive).parent_none_iff q u).mpr
        (show t ≤ q by omega)
      have right := ((mountain b.row b.positive).parent_none_iff q x).mpr
        (show height b.row x ≤ q by omega)
      exact left.trans right.symm
  · unfold topValue
    rw [← ht]
    exact v

theorem Tip.extract (h : Tip a b u x) : Control a.extract.row b.extract.row u x := by
  refine ⟨h.le, h.pre.rawExtract a.positive b.positive, (mountain a.row a.positive).topForest,
    (mountain b.row b.positive).topForest, rawExtract_parent_eq_topForest a.row a.positive,
    rawExtract_parent_eq_topForest b.row b.positive x, fun p _ => h.top p, ?_⟩
  exact fun p up path => False.elim (Nat.not_lt_of_ge up ((h.top p).mpr path).lt)

theorem Control.layers (h : Control a.row b.row u x) (sub : b.row.value x + d = a.row.value u)
    (pay : d < (Numeric.layers a k).row.value u) :
    Control (Numeric.layers a k).row (Numeric.layers b k).row u x ∧
      (Numeric.layers b k).row.value x + d = (Numeric.layers a k).row.value u := by
  induction k with
  | zero => exact ⟨h, sub⟩
  | succ k ih =>
    obtain ⟨g,v⟩ := ih (Nat.lt_of_lt_of_le pay (layers_value_le a k u))
    obtain ⟨tip,w⟩ := g.tip v (show d < topValue (Numeric.layers a k).row u from pay)
    exact ⟨tip.extract, w⟩

theorem Control.lower_tip (h : Control a.row b.row u x)
    (sub : b.row.value x + d = a.row.value u) (pay : d < (Numeric.layers a k).row.value u)
    (ik : i < k) : Tip (Numeric.layers a i) (Numeric.layers b i) u x := by
  obtain ⟨g,v⟩ := h.layers sub (Nat.lt_of_lt_of_le pay
    (layers_value_antitone a (show i ≤ k by omega) u))
  exact (g.tip v (Nat.lt_of_lt_of_le pay (layers_value_antitone a ik u))).1

/-- Everything needed to read the previous endpoint at the new seam. -/
structure Payment (a b : RootedRow) (u x k j c : Nat) : Prop where
  pre : a.row.AgreesBelow b.row x
  tip : ∀ i, i < k → Tip (layers a i) (layers b i) u x
  below : ∀ q, q < j →
    (rows (layers a k).row q).forest.parent u = (rows (layers b k).row q).forest.parent x
  bad : BadAt b k j x c

theorem Control.payment (h : Control a.row b.row u x)
    (sub : b.row.value x + d = a.row.value u)
    (anc : (Numeric.rows (Numeric.layers a k).row j).forest.Ancestor c u)
    (deficit : (Numeric.rows (Numeric.layers a k).row j).value c + 1 + d =
      (Numeric.rows (Numeric.layers a k).row j).value u) :
    Payment a b u x k j c := by
  have pay : d < (Numeric.rows (Numeric.layers a k).row j).value u := by omega
  have lo : d < (Numeric.layers a k).row.value u :=
    Nat.lt_of_lt_of_le pay (rows_value_antitone _ (Nat.zero_le _) _)
  obtain ⟨L,v⟩ := h.layers sub lo
  obtain ⟨T,w⟩ := L.rows v pay
  have e := Nat.add_right_cancel (w.trans deficit.symm)
  refine ⟨h.pre, fun _ ik => h.lower_tip sub lo ik, ?_, T.terminal anc e, ?_⟩
  · intro q qj
    obtain ⟨P,wq⟩ := L.rows v (Nat.lt_of_lt_of_le pay
      (rows_value_antitone _ (Nat.le_of_lt qj) _))
    exact (P.next wq (Nat.lt_of_lt_of_le pay (rows_value_antitone _ qj _))).1
  · exact e.trans (congrArg Nat.succ (T.pre.1 c (Nat.lt_of_lt_of_le anc.lt h.le)))

def reduced (a : RootedRow) (k j c u : Nat) : Nat :=
  a.row.value u - (rows (layers a k).row j).value u +
    (rows (layers a k).row j).value c + 1

/-- Every row supported by the actual endpoint can be selected, including
nonmaximal rows and nonterminal endpoints. -/
theorem endpoint (s : ZeroY.Expr) (len : s.values.length = x+1)
    (alive : (word s).row.forest.Ancestor u x ∨ u = x)
    (cu : c < u) (row : j < scores (word s) k c u) :
    ∃ t : ZeroY.Expr, ExpansionPath s t ∧ t.values.length = x+1 ∧
      (∀ p, p < x → s.values[p]? = t.values[p]?) ∧
      (word t).row.value x = reduced (word s) k j c u ∧
      Payment (word s) (word t) u x k j c ∧
      findBadRoot t.values t.legal x = some ⟨k, j, c⟩ := by
  let a := word s
  let r := rows (layers a k).row j
  have anc : r.forest.Ancestor c u := (score_iff (level a k) (Nat.ne_of_lt cu)).mp row
  have bound : r.value u ≤ a.row.value u :=
    Nat.le_trans (rows_value_antitone (layers a k).row (Nat.zero_le j) u)
      (layers_value_antitone a (Nat.zero_le k) u)
  have ux : a.row.value u ≤ a.row.value x := by
    rcases alive with path | rfl
    · exact Nat.le_of_lt (row_ancestor_value path).2
    · exact Nat.le_refl _
  let d := r.value u - (r.value c + 1)
  have cut : r.value c + 1 + d = r.value u :=
    Nat.add_sub_of_le (row_ancestor_value anc).2
  have reduced_eq : reduced a k j c u + d = a.row.value u := by
    change a.row.value u - r.value u + r.value c + 1 + d = a.row.value u
    omega
  have pos : 0 < reduced a k j c u := Nat.zero_lt_succ _
  obtain ⟨t, path, len', pre, val⟩ := lower_last s len pos (Nat.le_trans
    (show reduced a k j c u ≤ a.row.value u by omega) ux)
  have control := Control.bottom (word_agrees pre) alive
  have sub : (word t).row.value x + d = a.row.value u := by rw [val]; exact reduced_eq
  have P : Payment a (word t) u x k j c := control.payment sub anc cut
  refine ⟨t, path, len', pre, val, P, ?_⟩
  cases hz : findBadRoot t.values t.legal x with
  | none =>
    have eq := (word t).rootsOne x ((findBadRoot_none_iff _ _ _).mp hz)
    have gt := badAt_value_gt_one P.bad
    have lo : (layers (word t) k).row.value x ≤ (word t).row.value x :=
      layers_value_antitone _ (Nat.zero_le _) _
    omega
  | some z =>
    exact congrArg some (rootAddress_unique (w := ⟨k,j,c⟩)
      (findBadRoot_sound _ _ _ hz).2 P.bad)

end OneY.PairPTO.Native
