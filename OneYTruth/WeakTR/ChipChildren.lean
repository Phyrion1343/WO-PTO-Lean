import OneYTruth.WeakTR.ExposedBack

/-! Each second chip of a chosen first chip in the copy comes from a distinct earlier child of the original first chip. -/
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

def Second (s : ZeroY.Expr) (a x y : ℕ) :=
  Cap s y a ∧ par s 0 y = some x

noncomputable def children (s : ZeroY.Expr) (a x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range s.values.length).filter (Second s a x)

omit roll in
theorem child_iff : y ∈ children s a x ↔ y < s.values.length ∧ Second s a x y := by
  classical
  simp [children]

theorem Roll.child (l : c ≤ a) (j : a < last s) (t : Front s a x)
    (m : y ∈ children (expand s N) (column h b a) (column h b x)) :
    ∃ z, z < last s ∧ z ∈ children s a x ∧ column h b z = y := by
  obtain ⟨v,d,p⟩ := child_iff.mp m
  obtain ⟨z,g,q,rfl,_⟩ := roll.families.exact l j v d
  have e := roll.back b x z (l.trans t.1.spine.lt.le) g.le v (.direct p)
  exact ⟨z,g,child_iff.mpr ⟨g.trans_le (Nat.sub_le _ _),q,(t.1.companion q e).2⟩,rfl⟩

theorem Roll.child_frozen (l : a < c) (t : Front s a x) (j : x < last s)
    (m : y ∈ children (expand s N) a (column h b x)) :
    y < last s ∧ y ∈ children s a x := by
  obtain ⟨v,d,p⟩ := child_iff.mp m
  obtain ⟨w,q⟩ := roll.families.frozen l v d
  have e := w.trans roll.paid.lt
  rw [show column h b x = x from (cut h).parentCopy_good _ (t.before l j roll.paid roll.head)] at p
  exact ⟨e,child_iff.mpr ⟨e.trans_le (Nat.sub_le _ _),q,(((frozen s N).rows 0).2 _ e).trans p⟩⟩

#print axioms Roll.child
#print axioms Roll.child_frozen

end Seed

end OneY.WeakTR
