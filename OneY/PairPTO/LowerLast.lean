import OneY.PairPTO.NativeScore
import OneY.Dynamics
import OneY.Prefix
import ZeroY.Forest.MatrixParents

/-!
# Lowering the actual rightmost column

After expanding once, truncate at the first seam. Each such operation
subtracts exactly one from the final value and fixes its entire prefix.
-/

namespace OneY.PairPTO.Native

open Numeric

def word (s : ZeroY.Expr) : RootedRow := rootedSequence s.values s.legal

theorem lower_last (s : ZeroY.Expr) {x b : Nat} (len : s.values.length = x+1)
    (pos : 0 < b) (le : b ≤ (word s).row.value x) :
    ∃ t : ZeroY.Expr, ExpansionPath s t ∧ t.values.length = x+1 ∧
      (∀ p, p < x → s.values[p]? = t.values[p]?) ∧ (word t).row.value x = b := by
  generalize val : (word s).row.value x = v at le
  induction v using Nat.strongRecOn generalizing s with
  | ind v ih =>
    by_cases eq : v = b
    · exact ⟨s, .refl _, len, fun _ _ => rfl, val.trans eq⟩
    have last : s.values.length - 1 = x := by omega
    obtain ⟨z, root⟩ : ∃ z, findBadRoot s.values s.legal (s.values.length-1) = some z := by
      cases h : findBadRoot s.values s.legal (s.values.length-1) with
      | none =>
        rw [last] at h
        have e := (word s).rootsOne x ((findBadRoot_none_iff _ _ _).mp h)
        omega
      | some z => exact ⟨z, rfl⟩
    let t := (expand s 1).take (x+1)
    have rootLt := (rows (layers (word s) z.layer).row z.row).forest.parent_left
      ((findBadRoot_sound s.values s.legal _ root).2.1)
    have wide : x+1 ≤ (expand s 1).values.length := by
      change x+1 ≤ (expandValues s.values s.legal 1).length
      rw [expandValues_of_badRoot _ _ _ root, reconstructedValues_length, Nat.one_mul]
      omega
    have len' : t.values.length = x+1 := by
      exact (List.length_take).trans (Nat.min_eq_left wide)
    have dec : (word t).row.value x + 1 = (word s).row.value x := by
      change ((expandValues s.values s.legal 1).take (x+1))[x]?.getD 1 + 1 =
        s.values[x]?.getD 1
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self _)]
      have e := expandValues_first_seam_succ s.values s.legal 1 root (by decide)
      rw [last] at e
      exact e
    obtain ⟨u, path, lu, pre, out⟩ :=
      ih ((word t).row.value x) (by omega) t len' rfl (by omega)
    refine ⟨u, ((ExpansionPath.single s 1).trans (path_take _ _)).trans path,
      lu, ?_, out⟩
    intro p hp
    rw [← pre p hp]
    change s.values[p]? = ((expandValues s.values s.legal 1).take (x+1))[p]?
    rw [List.getElem?_take_of_lt (by omega : p < x+1)]
    exact (expandValues_prefix _ _ _ (by omega)).symm

theorem word_agrees {s t : ZeroY.Expr} {x : Nat}
    (p : ∀ j, j < x → s.values[j]? = t.values[j]?) :
    (word s).row.AgreesBelow (word t).row x :=
  ofSequence_agreesBelow _ _ x p

theorem score_agrees {a b : RootedRow} {n : Nat} (p : a.row.AgreesBelow b.row n)
    {x y : Nat} (hy : y < n) (i : Nat) : scores a i x y = scores b i x y := by
  have h := layers_agree_below a b p i
  by_cases e : x = y
  · subst x
    rw [scores, scores, score_diag, score_diag]
    exact congrArg Nat.succ (h.height hy)
  have eq : ∀ q, q < scores a i x y ↔ q < scores b i x y := by
    intro q
    rw [scores, scores, score_iff _ e, score_iff _ e]
    exact ParentForest.ancestor_prefix_iff _ _ n (h.rows q).2 hy
  have := eq (scores a i x y)
  have := eq (scores b i x y)
  omega

end OneY.PairPTO.Native
