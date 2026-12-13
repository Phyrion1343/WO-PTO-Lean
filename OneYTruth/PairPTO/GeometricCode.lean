import OneYTruth.PairPTO.ScriptTree
import OneYTruth.PairPTO.KBOrdinal
import OneYTruth.PairPTO.Growth

/-!
# The primitive-recursive geometric order

The parameter s is the actual number of layers. Each summand consists
exactly of the legal finite scripts from the corresponding initial table.
The natural coding includes no padding elements.
-/

namespace OneY.PairPTO

open Ordinal
open scoped Ordinal

def geomComparator (s : Nat) : Nat → Nat → Prop :=
  (Scripts.branch s).lt start

theorem uniform_geomComparator :
    PrimrecPred (fun z : Nat × Nat × Nat => geomComparator z.1 z.2.1 z.2.2) :=
  KB.Branching.uniform_lt start Scripts.branch Scripts.uniform_valid

theorem primrec_geomComparator (s : Nat) : PrimrecRel (geomComparator s) := by
  apply (Scripts.branch s).primrec_lt start
  exact Scripts.primrec_valid_comp (Primrec.const s) Primrec.fst Primrec.snd

theorem geom_wf_iff (s : Nat) :
    WellFounded (geomComparator s) ↔ ∀ n, Acc (R s) (start n) :=
  (Scripts.branch s).wf_sum_iff start

variable {s : Nat} (hs : 0 < s)

include hs in
theorem geomOrder : IsWellOrder Nat (geomComparator s) :=
  (Scripts.branch s).orderSum start (round_accessible hs)

noncomputable def beta (s : Nat) (hs : 0 < s) : Ordinal.{0} :=
  ⨆ n, roundRank hs n

theorem beta_lub : IsLUB (Set.range (roundRank hs)) (beta s hs) :=
  isLUB_ciSup bddAbove_of_small

theorem roundRank_lt_beta (n : Nat) : roundRank hs n < beta s hs :=
  lt_of_lt_of_le (roundRank_strict hs (Nat.lt_succ_self n))
    ((beta_lub hs).1 ⟨n+1, rfl⟩)

theorem beta_fixed : ω ^ beta s hs = beta s hs := by
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  have e : ω ^ beta s hs = ⨆ n, ω ^ roundRank hs n :=
    (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small
  rw [e, Ordinal.iSup_le_iff]
  exact fun n => (roundRank_growth hs n).trans (roundRank_lt_beta hs (n+1)).le

theorem geom_type :
    letI := geomOrder hs
    type (geomComparator s) = beta s hs :=
  (Scripts.branch s).type_sum_eq start (round_accessible hs)
    (beta_fixed hs) (beta_lub hs) (roundRank_lt_beta hs)

end OneY.PairPTO

#print axioms OneY.PairPTO.uniform_geomComparator
#print axioms OneY.PairPTO.geom_wf_iff
#print axioms OneY.PairPTO.geom_type
