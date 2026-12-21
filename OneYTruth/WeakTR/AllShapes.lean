import OneYTruth.WeakTR.GroundAfter

/-! Every genuine move out of the proposed fundamental sequence falls into one of the verified geometric cases. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Ground.next (d : Ground s) (N : ℕ) : Ground (expand s N) := by
  by_cases q : s.values = []
  · apply d.prefix (frozen s N) _ (Nat.sub_le _ _)
    change (expandValues s.values s.legal N).length ≤ s.values.length - 1
    have z : s.values.length - 1 = 0 := by rw [q]; rfl
    have w : (word s).row.forest.parent (s.values.length - 1) = none := by
      cases r : (word s).row.forest.parent (s.values.length - 1) with
      | none => rfl
      | some i => have := (word s).row.forest.parent_left r; omega
    rw [expandValues_of_no_parent _ _ _ w,List.length_take]
    exact min_le_left _ _
  rcases d.toShape.classify q with e|⟨k,c,h,r⟩|⟨a,H,p,h⟩|⟨a,z,w,g,h⟩
  · apply d.prefix (frozen s N) _ (Nat.sub_le _ _)
    change (expandValues s.values s.legal N).length ≤ s.values.length - 1
    rw [expandValues_of_no_parent _ _ _ e,List.length_take]
    exact min_le_left _ _
  · exact d.cold h r N
  · exact d.hot h N
  exact d.low ⟨z,w,g⟩ h N

theorem Ground.follow (d : Ground s) (r : ExpansionPath s t) : Ground t := by
  induction r with
  | refl => exact d
  | tail _ i ih => exact ih.next i

theorem all_shapes (m : ℕ) (r : ExpansionPath (F m) t) : Ground t :=
  (ground_initial.next m).follow r

theorem ground_interval (m : ℕ) (r : ExpansionPath (F m) t) (h : Hit t 1 0 a)
    (w : ht t a = 0) :
    ∀ x, a < x → x ≤ last t → BaseCap t a x := by
  have d := all_shapes m r
  have p := left_of_hit h
  have v : last t < t.values.length := by have := lt_last p; omega
  rcases d.tip _ v with q|⟨c,g⟩
  · have k := badAt_value_gt_one h
    change 1 < top t (last t) at k
    omega
  have z : a = c := Option.some.inj (h.1.symm.trans g.fires.1)
  subst c
  have l : BaseCap t a (last t) := by
    apply g.base
    obtain ⟨_,_,u,_⟩ := g
    rw [w] at u
    exact u.ht
  intro x u e
  rcases e.eq_or_lt with rfl|i
  · exact l
  exact d.flat _ _ v l x u i

#print axioms all_shapes
#print axioms ground_interval

end Seed

end OneY.WeakTR
