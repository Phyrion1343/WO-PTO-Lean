import OneYTruth.WeakTR.RootBand
import OneYTruth.WeakTR.ReadOwners

/-! Computable access to the complete ancestry relation and the row-origin annotations on a history index. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed
noncomputable def line (m i r : ℕ) := (Chart.row (Chart.initial (state m i)) r).2
noncomputable def reaches (m i r x y : ℕ) := (Chart.chain (line m i r) y).contains x = true

theorem reaches_iff {r x y : ℕ} (v : y < width m i) :
    reaches m i r x y ↔ anc (expr m i) r x y := by
  have t : Chart.Records (line m i r) (band (expr m i) 0 r).forest (width m i) :=
    fun _ l => atPar_eq l _
  unfold reaches
  rw [Chart.chain_eq t v,ZeroY.Forest.ancestorChain_contains_iff (band (expr m i) 0 r).forest.parent_left]
  exact ⟨ParentForest.ancestor_of_zeroY,ParentForest.ancestor_to_zeroY⟩

variable {α : Type} [Primcodable α]
theorem reaches_pr {p q x y : α → ℕ} (m)
    (a : Primrec p) (b : Primrec q) (c : Primrec x) (d : Primrec y) :
    PrimrecPred fun z => reaches m (p z) (q z) (x z) (y z) := by
  have r := Chart.chain_pr.comp (Primrec.snd.comp (Chart.row_pr.comp
    (Chart.initial_pr.comp ((state_list m).comp a)) b)) d
  exact Primrec.eq.comp (Chart.contains_pr r c) (Primrec.const true)

noncomputable def priced (m i r a x y : ℕ) :=
  atHeight m i a = r ∧ (a = x ∨ reaches m i r a x) ∧ reaches m i r x y

theorem priced_iff {r a x y : ℕ} (v : y < width m i) :
    priced m i r a x y ↔ CostRoot (expr m i) r a x y := by
  rw [priced,reaches_iff v,CostRoot,and_assoc.symm]
  refine and_congr_left ?_
  intro w
  have k := w.lt.trans v
  rw [reaches_iff k,Origin]
  by_cases l : a < width m i
  · rw [atHeight_eq l]
    exact and_congr_right fun e => by rw [full,e]
  have b : x < a := by omega
  constructor
  · rintro ⟨_,rfl|p⟩
    · omega
    exact (b.asymm p.lt).elim
  rintro ⟨_,rfl|p⟩
  · omega
  exact (b.asymm p.lt).elim

theorem priced_pr {p q a x y : α → ℕ} (m)
    (u : Primrec p) (v : Primrec q) (b : Primrec a) (c : Primrec x) (d : Primrec y) :
    PrimrecPred fun z => priced m (p z) (q z) (a z) (x z) (y z) :=
  (Primrec.eq.comp ((atHeight_pr m).comp u b) v).and
    (((Primrec.eq.comp b c).or (reaches_pr m u v b c)).and (reaches_pr m u v c d))

#print axioms priced_iff
#print axioms priced_pr
end Script

end OneY.WeakTR
