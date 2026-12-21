import OneYTruth.WeakTR.Entry

/-! One installation supports a fresh hot payment and all its later users. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

def station (z A a n : ℕ) : Entry := ⟨z,A,a,left a n⟩

namespace Prepared
variable (d : Prepared s a (H+1) p y n)
include d

theorem panel (k : anc s 13 z y) (h : ht s y = H) (v : 13 < H) (topZ : top s z = 1) :
    Panel s (station z y a n) := by
  have e : ht s a = H+1 := d.headcol.ht
  have c : ht s (endAt a n) = H+1 := d.D.ht
  change Panel s ⟨z,y,a,left a n⟩
  refine ⟨k,topZ,v.trans_eq h.symm,d.headcol.above h (by omega),d.headcol.top,
    (by change a < left a n; unfold left; omega),?_,?_,
    d.D.above h (by omega),(show 13 < H+1 by omega).trans_eq c.symm,d.D.top,d.D.bottom,?_⟩
  · exact e.symm ▸ d.front
  · exact e.symm ▸ d.back
  exact c.symm ▸ d.follower

theorem use (k : anc s 13 z y) (h : ht s y = H) (v : 13 < H) (topZ : top s z = 1)
    (l : 0 < b) (r : b ≤ N) : Usable (expand s N) (station z y a n) (d.root b) := by
  have t : (station z y a n).d < last s := by
    rw [d.endpoint]
    exact Nat.lt_succ_self _
  have u : (station z y a n).g < last s := by
    rw [d.endpoint]
    exact (show left a n+1 < left a n+2+2 by omega)
  refine ⟨(d.panel k h v topZ).keep (frozen s N) t,?_,d.on_path l r,
    d.bypass l r (Nat.lt_succ_self _) u,?_⟩
  · have m := d.span l r
    rw [d.root_zero] at m
    exact m
  exact t.trans_le (d.root_one ▸ d.root_mono.monotone (show 1 ≤ b from l))

end Prepared

theorem install (d : Supply s a H p (n+1)) (spare : ℕ) :
    ∃ (u : ZeroY.Expr) (e : Entry) (K : ℕ), ExpansionPath s u ∧ Fixes s u (last s) ∧ last s ≤ e.z ∧ full u a e.T ∧
      ht s a + spare < ht u e.z ∧ e.d+1 = last u ∧
      (∀ w, (∀ N b, 0 < b → b ≤ N → Usable (expand s N) w (d.root b)) → Usable u w e.T) ∧
      ∃ g : Supply u e.T K e.f n, ∀ N b, 0 < b → b ≤ N → Usable (expand u N) e (g.root b) := by
  let i := spare+14
  let S := expand s (i+2)
  let z := d.root i
  let A := d.root (i+1)
  let T := d.root (i+2)
  have h : Chip S T (H+(i+1)+1) 1 (d.atCol (i+1) p) A := d.seam (b:=i+1) (N:=i+2) (Nat.lt_succ_self _)
  obtain ⟨u,path,l,b⟩ := restart (d.stock (N:=i+2) le_rfl) h
  have v : 13 < H+(i+1) := by unfold i; omega
  have za : anc S 13 z A :=
    down (d.root_full (b:=i) (N:=i+2) ((Nat.lt_succ_self i).trans (Nat.lt_succ_self _)))
      (by rw [d.root_height (by omega)]; unfold i; omega)
  have at' : last s ≤ z := by
    have j := d.root_mono.monotone (show 1 ≤ i by unfold i; omega)
    rw [d.root_one] at j
    exact j
  have atT : full S a T := by
    have g := d.span (show 0 < i+2 by omega) (le_refl _)
    rw [d.root_zero] at g
    exact g
  have ha : A < T := d.root_mono (Nat.lt_succ_self _)
  have hl : T < endAt T n := by unfold endAt left; omega
  have cut : last s ≤ T := by
    have j := d.root_mono.monotone (show 1 ≤ i+2 by omega)
    rw [d.root_one] at j
    exact j
  have r : ht S A = H+(i+1) := d.root_height (b:=i+1) (N:=i+2) (Nat.le_succ _)
  have t : ht S z = H+i := d.root_height (b:=i) (N:=i+2) (by omega)
  refine ⟨u,station z A T n,H+(i+1)+1,(ExpansionPath.single s _).trans path,
    combine (frozen s _) l le_rfl (cut.trans hl.le),at',keep_full l hl atT,?_,?_,?_,
    b.toSupply,fun _ _ w j => b.use ((keep_anc l (ha.trans hl)).mp za)
      ((l.height (ha.trans hl)).symm.trans r) v ((l.topValue (za.lt.trans (ha.trans hl))).symm.trans
        (d.root_top (b:=i) (N:=i+2) (by omega))) w j⟩
  · change ht s a + spare < ht u z
    rw [d.base,← (show ht S z = ht u z from l.height (za.lt.trans (ha.trans hl))),t]
    unfold i; omega
  · rw [b.endpoint]; rfl
  intro w o
  have q : Usable S w T := o _ _ (by omega) le_rfl
  exact ⟨q.toPanel.keep l (q.later.trans hl),keep_full l hl q.reach,
    (keep_anc l hl).mp q.access,mt (keep_anc l hl).mpr q.skipped,q.later⟩

#print axioms install

end Seed

end OneY.WeakTR
