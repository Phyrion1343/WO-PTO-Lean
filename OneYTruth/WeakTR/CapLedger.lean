import OneYTruth.WeakTR.CapIdentity

/-! A family in one selected copy consists exactly of inherited chips from that copy, or unchanged chips from a frozen family. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable {K : ℕ}
def FamilyBack (h : Hit s K k c) (N : ℕ) :=
  ∀ b x y, b ≤ N → x < last s → Cap (expand s N) (column h b x) y →
    ∃ a, Cap s x a ∧ y = column h b a ∧ (c ≤ a ∨ x < c)

theorem ordinary_families (d : Shape s) (h : Hit s 0 k c) (r : 0 < k) (N : ℕ) :
    FamilyBack h N := fun _ _ _ l v t => d.cold_cap h r l v t

theorem raised_families (d : Ground s) (h : Hit s 1 0 c) (N : ℕ) :
    FamilyBack h N := by
  intro b x y l v t
  have e := d.toShape.lift h
  rcases Nat.eq_zero_or_pos (ht s c) with m|m
  · exact Shape.low_cap d h (e.base (by rw [e.tall,m])) l v t
  obtain ⟨p,z,q,_⟩ := e
  let hot : Hot s c (ht s c) z := ⟨m,rfl,p,q⟩
  exact d.toShape.hot_cap hot l v t

theorem FamilyBack.frozen {h : Hit s K k c} (r : FamilyBack h N)
    (l : a < c) (v : x < (expand s N).values.length) (t : Cap (expand s N) x a) :
    x < c ∧ Cap s x a := by
  obtain ⟨b,y,u,q,rfl⟩ := old_column h v
  obtain ⟨z,g,e,m⟩ := r b y a u q t
  obtain ⟨v,w,i⟩ := frozen_family h e.symm m l
  rwa [w,v,and_iff_right i]

theorem FamilyBack.exact {h : Hit s K k c} (r : FamilyBack h N)
    (l : c ≤ a) (j : a < last s) (v : x < (expand s N).values.length)
    (t : Cap (expand s N) x (column h b a)) :
    ∃ y, y < last s ∧ Cap s y a ∧ x = column h b y ∧ b ≤ N := by
  obtain ⟨i,y,u,q,rfl⟩ := old_column h v
  obtain ⟨z,g,e,m⟩ := r i y _ u q t
  have zc : c ≤ z := by
    by_contra! w
    unfold column at e
    rw [(cut h).parentCopy_bad b l,(cut h).parentCopy_good i w] at e
    omega
  obtain ⟨rfl,rfl⟩ := same_batch h l j zc (g.spine.lt.trans q) e
  exact ⟨y,q,g,rfl,u⟩

#print axioms FamilyBack.exact
#print axioms raised_families

end Seed

end OneY.WeakTR
