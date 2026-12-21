import OneYTruth.WeakTR.CapBranches

/-! Read the first and second chips in a given family after copying. Every visible chip in that family is accounted for in its own batch. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem raised_iff (h : Hit s 1 0 c) (v : y ≤ last s)
    (l : column h b y < (expand s N).values.length)
    : anc (expand s N) 0 (column h b x) (column h b y) ↔ anc s 0 x y := by
  let C := Low.ctx h
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) 0 t = (C.row 0).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.search 0 0 g
  exact (ParentForest.ancestor_prefix_iff _ _ _ eq l).trans
    (Blocks.low_path C b (Nat.zero_le _) v)

variable {K : ℕ}
structure Roll (h : Hit s K k c) (N : ℕ) : Prop where
  families : FamilyBack h N
  back : KeepsBottom h N
  path : ∀ b x y, b ≤ N → y < last s → anc s 0 x y →
    anc (expand s N) 0 (column h b x) (column h b y)
  paid : anc s 0 c (last s)
  head : top s c = 1

theorem Roll.cold (d : Shape s) (h : Hit s 0 k c) (v : 0 < k) (N : ℕ) : Roll h N :=
  ⟨ordinary_families d h v _,cold_back _ _,fun _ _ _ l t a => Cold.link h a l t,
    down (show anc s k c (last s) from .direct h.1) (Nat.zero_le _),
    (d.regular h).resolve_right v.ne'⟩

theorem Roll.hot (d : Ground s) (h : Hit s 1 0 c) (N : ℕ) : Roll h N := by
  refine ⟨raised_families d h _,heat_back _ _,?_,
    down (d.toShape.lift h).spine (Nat.zero_le _),(d.toShape.lift h).1⟩
  intro b x y l v t
  exact (raised_iff h v.le (by rw [h.width];exact column_lt h l v)).mpr t

variable {h : Hit s K k c} (roll : Roll h N)
include roll

theorem Roll.front (l : c ≤ a) (j : a < last s) (v : x < (expand s N).values.length)
    (t : Front (expand s N) (column h b a) x) :
    ∃ y, y < last s ∧ Front s a y ∧ x = column h b y ∧ b ≤ N := by
  obtain ⟨y,f,d,rfl,e⟩ := roll.families.exact l j v t.1
  exact ⟨y,f,d.front_of_copy t (fun _ _ => roll.path _ _ _ e f),rfl,e⟩

theorem Roll.fixed_front (l : a < c) (v : x < (expand s N).values.length)
    (t : Front (expand s N) a x) : x < c ∧ Front s a x := by
  obtain ⟨w,d⟩ := roll.families.frozen l v t.1
  exact ⟨w,d,(((frozen s N).rows 0).2 _ (w.trans roll.paid.lt)).trans t.2⟩

#print axioms Roll.front
#print axioms Roll.hot

end Seed

end OneY.WeakTR
