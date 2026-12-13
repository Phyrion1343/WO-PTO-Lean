import TBMS.UnitCopy
import ZeroY.Structural.Prefix

/-! Clipping the top of the final column on a fixed common row grid. -/
namespace TBMS.Geometry

open TBMS.Bands YesMetaZFC.BMS

private theorem same_prefix_entry (pre : BMSArray) (a b : List Nat) (i j : Nat)
    (h : i < pre.length) : entry? (pre ++ [a]) i j = entry? (pre ++ [b]) i j := by
  simp [entry?,List.getElem?_append_left h]

private theorem same_prefix_parent (pre : BMSArray) (a b : List Nat) (i j : Nat)
    (h : i < pre.length) : parent j (pre ++ [a]) i = parent j (pre ++ [b]) i := by
  have cut (c : List Nat) : parent j pre i = parent j (pre ++ [c]) i := by
    simpa using (ZeroY.bms_parent_take (array := pre ++ [c]) (count := pre.length)
      (column := i) (by simpa using h) j)
  exact (cut a).symm.trans (cut b)

private theorem same_prefix_anc (pre : BMSArray) (a b : List Nat) (i k j : Nat)
    (h : k < pre.length) : isAncestor (pre ++ [a]) j i k = isAncestor (pre ++ [b]) j i k := by
  have cut (c : List Nat) : isAncestor pre j i k = isAncestor (pre ++ [c]) j i k := by
    simpa using (ZeroY.bms_isAncestor_take (array := pre ++ [c]) (count := pre.length)
      (column := k) (by simpa using h) j i)
  exact (cut a).symm.trans (cut b)

private theorem parents_through {a b : BMSArray} (width : a.length = b.length)
    {k : Nat} (same : ∀ j ≤ k, ∀ i, entry? a i j = entry? b i j) : parent k a = parent k b := by
  induction k with
  | zero =>
    funext i
    apply parent_congr width
    intro p
    simp [entryLess,same 0 le_rfl]
  | succ k ih =>
    have prev := ih (fun j hj => same j (by omega))
    funext i
    apply parent_congr width
    intro p
    simp only [parentEligible_succ_eq_entryLess,isAncestor,prev,entryLess,same _ le_rfl]

structure ClippedColumn (old new : List Nat) (cut : Nat) : Prop where
  below : ∀ j < cut, new[j]? = old[j]?
  above : ∀ j, cut ≤ j → (new[j]?).getD 0 = 0

namespace ClippedColumn

private theorem entries_before {old new : List Nat} {cut : Nat} (h : ClippedColumn old new cut)
    (pre : BMSArray) (j : Nat) (hj : j < cut) (i : Nat) :
    entry? (pre ++ [new]) i j = entry? (pre ++ [old]) i j := by
  by_cases before : i < pre.length
  · exact same_prefix_entry _ _ _ _ _ before
  · by_cases final : i = pre.length
    · simpa [entry?, final] using h.below j hj
    · have gone (c : List Nat) : (pre ++ [c])[i]? = none := List.getElem?_eq_none (by simp; omega)
      simp [entry?, gone]

private theorem none_of_final_zero {old new : List Nat} {cut : Nat} (clip : ClippedColumn old new cut)
    (pre : BMSArray) (j : Nat) (hj : cut ≤ j) : parent j (pre ++ [new]) pre.length = none := by
  cases hp : parent j (pre ++ [new]) pre.length with
  | none => rfl
  | some p =>
    obtain ⟨l,r,_,hr,lt⟩ := parent_some_entry_lt hp
    have v := clip.above j hj
    have hget : new[j]? = some r := by simpa [entry?] using hr
    simp [hget] at v
    omega

theorem edges {old new : List Nat} {cut : Nat} (clip : ClippedColumn old new cut)
    (pre : BMSArray) (j i k : Nat) (edge : isAncestor (pre ++ [new]) j i k = true) :
    isAncestor (pre ++ [old]) j i k = true := by
  by_cases hj : j < cut
  · have pars := parents_through (a := pre ++ [new]) (b := pre ++ [old]) (by simp)
      (fun t (ht : t ≤ j) => clip.entries_before pre t (by omega))
    simpa only [isAncestor, pars] using edge
  · by_cases hk : k < pre.length
    · simpa only [same_prefix_anc pre new old i k j hk] using edge
    · have hcol : k < (pre ++ [new]).length := by
        cases hp : parent j (pre ++ [new]) k with
        | none => simp [isAncestor_eq_false_of_parent_none hp] at edge
        | some q => exact parent_some_target_valid hp
      have e : k = pre.length := by simp at hcol; omega
      subst k
      have no := isAncestor_eq_false_of_parent_none (ancestor := i) (clip.none_of_final_zero pre j (by omega))
      simp [no] at edge

theorem units {old new : List Nat} {cut : Nat} (clip : ClippedColumn old new cut)
    (pre : BMSArray) (units : ∀ j, UnitRow (pre ++ [old]) j) (j : Nat) :
    UnitRow (pre ++ [new]) j := by
  by_cases hj : j < cut
  · have pars := parents_through (a := pre ++ [new]) (b := pre ++ [old]) (by simp)
      (fun t (ht : t ≤ j) => clip.entries_before pre t (by omega))
    simpa only [UnitRow,value,pars,clip.entries_before pre j hj] using units j
  · intro i
    by_cases before : i < pre.length
    · have hp := same_prefix_parent pre new old i j before
      have hv (p : Nat) (h : p < pre.length) :
          value (pre ++ [new]) j p = value (pre ++ [old]) j p :=
        congrArg (·.getD 0) (same_prefix_entry pre new old p j h)
      rw [hp,hv i before]
      have oldU := units j i
      cases e : parent j (pre ++ [old]) i with
      | none => simpa [e] using oldU
      | some p => simpa [e,hv p ((parent_some_lt e).trans before)] using oldU
    · by_cases eq : i = pre.length
      · subst i
        rw [clip.none_of_final_zero pre j (by omega)]
        simpa [value,entry?] using clip.above j (by omega)
      · have wide : (pre ++ [new]).length ≤ i := by simp; omega
        have nop : parent j (pre ++ [new]) i = none := by
          cases e : parent j (pre ++ [new]) i with
          | none => rfl
          | some p => exact False.elim (Nat.not_lt.mpr wide (parent_some_target_valid e))
        simp [value,entry?,nop,List.getElem?_eq_none wide]

end ClippedColumn
end TBMS.Geometry
