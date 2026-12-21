import OneYTruth.PairPTO.ActualOrdinal
import OneY.PairPTO.LowerLast
import OneY.ExpansionCanonical

/-!
# Certificates for individual 1-Y steps

Use the uniqueness of the bad cell to avoid evaluating the full search.
Only the layers down to that cell are needed for numerical reconstruction.
-/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

variable {s t : ZeroY.Expr} {k r x y n : ℕ}

abbrev Hit (s : ZeroY.Expr) (k r y : ℕ) :=
  BadAt (word s) k r (s.values.length-1) y

theorem Hit.search (h : Hit s k r y) :
    findBadRoot s.values s.legal (s.values.length-1) = some ⟨k,r,y⟩ := by
  cases e : findBadRoot s.values s.legal (s.values.length-1) with
  | none =>
    have a := (word s).rootsOne _ ((findBadRoot_none_iff _ _ _).mp e)
    have b := badAt_value_gt_one h
    have c := layers_value_antitone (word s) (Nat.zero_le k) (s.values.length-1)
    exact False.elim ((b.trans_le c).ne a.symm)
  | some z =>
    exact congrArg some (rootAddress_unique (w := ⟨k,r,y⟩)
      (findBadRoot_sound _ _ _ e).2 h)

theorem Hit.width (h : Hit s k r y) (n : ℕ) :
    (expand s n).values.length = s.values.length-1+n*(s.values.length-1-y) := by
  change (expandValues s.values s.legal n).length = _
  rw [expandValues_of_badRoot _ _ _ h.search,reconstructedValues_length]

theorem Hit.cell (h : Hit s k r y) (n : ℕ) (a : x < s.values.length-1+n*(s.values.length-1-y)) :
    (expand s n).values[x]? = some (lowerTowerValues (word s) h 0 x) := by
  change (expandValues s.values s.legal n)[x]? = _
  rw [expandValues_of_badRoot _ _ _ h.search]
  simp only [reconstructedValues,List.getElem?_map,List.getElem?_range a,Option.map_some,
    assemble_expanded_sequence_lower]
  exact congrArg some (congrFun (lowerTowerBase_value (word s) h (Nat.zero_le _)) x)

theorem Hit.flat (h : Hit s 0 0 y) (n : ℕ) (b : y ≤ x)
    (a : x < s.values.length-1+n*(s.values.length-1-y)) :
    (expand s n).values[x]? = s.values[y+(x-y)%(s.values.length-1-y)]? := by
  rw [h.cell n a,lowerTowerValues_active (word s) h]
  let C := badAtTerminalContext (word s) h
  have eq : (badAtTerminalBase (word s) h).value x =
      (word s).row.value (C.ordinaryContext.source0 x) :=
    badAtTerminal_value_above (word s) h (Nat.zero_le 0) x
  rw [eq]
  have p := C.ordinaryContext.source0_bounds x
  change C.ordinaryContext.source0 x < s.values.length-1 at p
  have e : C.ordinaryContext.source0 x = y+(x-y)%(s.values.length-1-y) := by
    unfold OrdinaryCopy.Context.source0
    rw [if_neg (Nat.not_lt_of_ge (show C.ordinaryContext.coordinates.y ≤ x from b))]
    rfl
  rw [e] at p ⊢
  change some (s.values[y+(x-y)%(s.values.length-1-y)]?.getD 1) = _
  simp [List.getElem?_eq_getElem (show y+(x-y)%(s.values.length-1-y) < s.values.length by omega)]

theorem lower (a : s.values = t.values.take x ++ [n])
    (e : t.values = t.values.take x ++ [y]) (len : t.values.length = x+1)
    (pos : 0 < y) (le : y ≤ n) : ExpansionPath s t := by
  have l : s.values.length = x+1 := by simp [a,len]
  have u : (word s).row.value x = n := by
    change s.values[x]?.getD 1 = _
    rw [a,List.getElem?_append_right (by simp)]
    simp [len]
  obtain ⟨z,p,b,c,d⟩ := lower_last s l pos (le.trans_eq u.symm)
  have eq : z = t := by
    apply ZeroY.Expr.ext
    apply List.ext_getElem?; intro j
    rcases lt_trichotomy j x with h|rfl|h
    · rw [← c _ h,a,List.getElem?_append_left (by simp [len,h]),List.getElem?_take_of_lt h]
    · change z.values[j]?.getD 1 = y at d
      rw [List.getElem?_eq_getElem (show j < z.values.length by omega)] at d
      rw [List.getElem?_eq_getElem (show j < z.values.length by omega),e,List.getElem?_append_right (by simp)]
      simp [len] at d ⊢
      exact d
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  exact eq ▸ p

end OneY.WeakTR
