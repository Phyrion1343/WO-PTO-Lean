import OneYTruth.WeakTR.SeamOrigin

/-! All genuine descendants of the approximants have at most two extraction levels. The bound holds at every column, including the seam. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ}

theorem left_of_hit (h : Hit s K k c) : c < last s := (cut h).root_lt_last

theorem old_column (h : Hit s K k c) (v : y < (expand s N).values.length) :
    ∃ b x, b ≤ N ∧ x < last s ∧ column h b x = y := by
  by_cases l : y < c
  · exact ⟨0,y,Nat.zero_le _,l.trans (left_of_hit h),(cut h).parentCopy_zero _⟩
  let w := last s - c
  have u : 0 < w := Nat.sub_pos_of_lt (left_of_hit h)
  let q := (y-c) / w
  let r := (y-c) % w
  have p : r < w := Nat.mod_lt _ u
  have m : r + w*q = y-c := Nat.mod_add_div _ _
  have j : y < last s + N*w := (h.width N) ▸ v
  have t : c + w = last s := Nat.add_sub_of_le (left_of_hit h).le
  have b : q ≤ N := by
    apply Nat.le_of_lt_succ
    rw [show q = (y-c) / w from rfl,Nat.div_lt_iff_lt_mul u,Nat.succ_mul]
    omega
  refine ⟨q,c+r,b,by omega,?_⟩
  unfold column
  rw [(cut h).parentCopy_bad q (show c ≤ c+r from Nat.le_add_right _ _)]
  change c+r+q*w = y
  rw [Nat.mul_comm q]
  omega

def ThinTips (s : ZeroY.Expr) := ∀ x, x < s.values.length → top s x ≤ 2

theorem thin_initial : ThinTips theta := by
  intro x q
  change x < 12 at q
  have : ∀ i : Fin 12, top theta i.val ≤ 2 := by decide +kernel
  exact this ⟨x,q⟩

theorem ThinTips.next (d : ThinTips s) (N : ℕ) : ThinTips (expand s N) := by
  intro y v
  cases e : findBadRoot s.values s.legal (last s) with
  | none =>
    change y < (expandValues s.values s.legal N).length at v
    rw [expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp e),List.length_take] at v
    have u := lt_min_iff.mp v
    exact ((frozen s N).topValue u.1).symm.trans_le (d _ u.2)
  | some r =>
    obtain ⟨K,k,c⟩ := r
    have h : Hit s K k c := (findBadRoot_sound _ _ _ e).2
    have len := lt_last (left_of_hit h)
    obtain ⟨b,x,l,g,rfl⟩ := old_column h v
    have u := d x (by omega)
    cases K with
    | zero => exact (Cold.profile h l g).2.trans_le u
    | succ K =>
      have f : (word s).extract.row.value (last s) ≤ 2 := d _ (by omega)
      have h₀ : BadAt (word s).extract K k (last s) c := by
        unfold BadAt
        rw [layers_extract]
        exact h
      have w := badAt_layer_bound h₀
      obtain rfl : K = 0 := by omega
      have t : k < height (word s).extract.row (last s) := badAt_row_bound h₀
      have p := height_lt _ ((word s).extract.positive (last s))
      exact (column_rows h l g 0 0 (fun _ => by omega)).1.trans_le u


theorem ThinTips.follow (d : ThinTips s) (r : ExpansionPath s t) : ThinTips t := by
  induction r with
  | refl => exact d
  | tail _ i ih => exact ih.next i

theorem all_thin (m : ℕ) (r : ExpansionPath (F m) t) : ThinTips t :=
  (thin_initial.next m).follow r

theorem upper_one (d : ThinTips s) (l : x < s.values.length) (i : ℕ) :
    (layers (word s) (i+2)).row.value x = 1 := by
  rw [← layers_extract]
  exact layers_one_of_bound _ (show (word s).extract.row.value x ≤ i+1+1 from
    (d _ l).trans (by omega))

#print axioms all_thin
#print axioms upper_one
#print axioms ThinTips.next

end Seed

end OneY.WeakTR
