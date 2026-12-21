import OneYTruth.WeakTR.CapLedger

/-! Translation of the bottom relation across a genuine extraction, including cuts with floor zero. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem raised_back (h : Hit s 1 0 c) (v : y ≤ last s)
    (l : column h b y < (expand s N).values.length)
    (q : anc (expand s N) 0 (column h b x) (column h b y)) : anc s 0 x y := by
  let C := Low.ctx h
  have eq : ∀ t, t < (expand s N).values.length →
      par (expand s N) 0 t = (C.row 0).parent t :=
    fun _ g => expandValues_parent_of_badRoot s.values s.legal N h.search 0 0 g
  exact (Blocks.low_path C b (Nat.zero_le _) v).mp
    ((ParentForest.ancestor_prefix_iff _ _ _ eq l).mp q)

variable {K : ℕ}

def KeepsBottom (h : Hit s K k c) (N : ℕ) :=
  ∀ b x y, c ≤ x → y ≤ last s → column h b y < (expand s N).values.length →
    anc (expand s N) 0 (column h b x) (column h b y) → anc s 0 x y

theorem cold_back (h : Hit s 0 k c) (N : ℕ) : KeepsBottom h N :=
  fun _ _ _ r v => Cold.back h v r

theorem heat_back (h : Hit s 1 0 c) (N : ℕ) : KeepsBottom h N :=
  fun _ _ _ _ v => raised_back h v

theorem Cap.front_of_copy {h : Hit s K k c}
    (t : Cap s x a)
    (p : Front (expand s N) (column h b a) (column h b x))
    (forward : ∀ z, a < z → anc s 0 z x →
      anc (expand s N) 0 (column h b z) (column h b x)) : Front s a x := by
  refine ⟨t,?_⟩
  rcases t.bottom with u|⟨z,u,q,_⟩
  · exact u
  have j := q.spine.lt
  have g : StrictMono (column h b) := fun _ _ k => RootIndexed.parentCopy_strict_mono _ _ k
  exact (no_through p.2 (g j) (forward _ j (.direct u))).elim

#print axioms raised_back

end Seed

end OneY.WeakTR
