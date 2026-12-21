import OneYTruth.WeakTR.ChipChildren

/-! A surviving first chip cannot gain second children at a positive cut. It loses one if the last chip was its child. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ} {h : Hit s K k c} (roll : Roll h N)
include roll

theorem Roll.inventory (t : Front s a x) (j : x < last s) :
    children (expand s N) (column h b a) (column h b x) ⊆
      ((children s a x).erase (last s)).image (column h b) := by
  intro y m
  apply Finset.mem_image.mpr
  rcases le_or_gt c a with l|l
  · obtain ⟨z,w,v,r⟩ := roll.child l (t.1.spine.lt.trans j) t m
    exact ⟨z,Finset.mem_erase.mpr ⟨w.ne,v⟩,r⟩
  rw [show column h b a = a from (cut h).parentCopy_good _ l] at m
  obtain ⟨w,v⟩ := roll.child_frozen l t j m
  have p := roll.families.frozen l (child_iff.mp m).1 (child_iff.mp m).2.1
  exact ⟨y,Finset.mem_erase.mpr ⟨w.ne,v⟩,(cut h).parentCopy_good _ p.1⟩

theorem Roll.stock_le (t : Front s a x) (j : x < last s) :
    (children (expand s N) (column h b a) (column h b x)).card ≤ (children s a x).card :=
  (Finset.card_le_card (roll.inventory t j)).trans
    (Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _)))

theorem Roll.stock_lt (t : Front s a x) (j : x < last s)
    (p : Second s a x (last s)) :
    (children (expand s N) (column h b a) (column h b x)).card < (children s a x).card := by
  have m : last s ∈ children s a x :=
    child_iff.mpr ⟨by unfold last at *; omega,p⟩
  exact ((Finset.card_le_card (roll.inventory t j)).trans
    Finset.card_image_le).trans_lt (Finset.card_lt_card (Finset.erase_ssubset m))

#print axioms Roll.stock_lt

end Seed

end OneY.WeakTR
