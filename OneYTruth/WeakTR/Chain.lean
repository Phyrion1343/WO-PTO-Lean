import OneYTruth.WeakTR.History
import OneYTruth.WeakTR.Assembly

/-! One genuine user word, arbitrarily many separate public declarations and spare columns. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

theorem Usable.keep {e : Entry} (d : Usable s e b) (k : Fixes s u n) (l : b < n) :
    Usable u e b :=
  ⟨d.toPanel.keep k (d.later.trans l),keep_full k l d.reach,(keep_anc k l).mp d.access,
    mt (keep_anc k l).mpr d.skipped,d.later⟩

structure Ready (s : ZeroY.Expr) (L : List Entry) (q : ℕ → ℕ) (N : ℕ) : Prop where
  lastEq : last s = q N
  order : L.Pairwise (fun u v => u.d < v.z)
  height : ∀ i, i ≤ N → 14+i ≤ ht s (q i)
  rising : ∀ i, i < N → ht s (q (i+1)) = ht s (q i)+1
  access : ∀ i j, i < j → j ≤ N → full s (q i) (q j)
  ones : ∀ i, i ≤ N → top s (q i) = 1
  available : ∀ w ∈ L, ∀ i, i ≤ N → Usable s w (q i)

theorem common (n N : ℕ) :
    ∃ (s : ZeroY.Expr) (L : List Entry) (q : ℕ → ℕ),
      ExpansionPath (F n) s ∧ L.length = n ∧ Ready s L q N := by
  obtain ⟨u,L,A,K,P,g,path,len,c,t,_,_⟩ := finite_layout n N
  let w := expand u (14+N)
  let q (i : ℕ) := g.root (14+i)
  have v : q N < w.values.length := g.in_range (le_refl _) g.lt
  have d := cropped w (q N)
  have xr (i) (l : i ≤ N) : q i < q N + 1 :=
    Nat.lt_succ_of_le (g.root_mono.monotone (Nat.add_le_add_left l _))
  have z (i) (l : i ≤ N) : ht (crop w (q N)) (q i) = K+(14+i) :=
    (d.height (xr i l)).symm.trans (g.root_height (Nat.add_le_add_left l _))
  refine ⟨crop w (q N),L,q,path.trans ((ExpansionPath.single u _).trans (path_take _ _)),len,
    by rw [last,crop_len v,Nat.add_sub_cancel],c,
    fun i l => (Nat.le_add_left _ _).trans_eq (z i l).symm,?_,?_,?_,?_⟩
  · intro i l
    rw [z (i+1) l,z i l.le]; omega
  · intro i j l u
    exact keep_full d (xr _ u) (g.span (Nat.add_lt_add_left l _) (Nat.add_le_add_left u _))
  · intro i l
    exact (d.topValue (xr i l)).symm.trans (g.root_top (Nat.add_le_add_left l _))
  intro e m i l
  exact (t e m _ (14+i) (by omega) (Nat.add_le_add_left l _)).keep d (xr _ l)

theorem stages (n N : ℕ) :
    ∃ (s : GeneratedExpr) (L : List Entry) (q : ℕ → ℕ),
      rho s ≤ rho (term n) ∧ L.length = n ∧ Ready s.val L q N := by
  obtain ⟨s,L,q,d,l,r⟩ := common n N
  let t : GeneratedExpr := ⟨s,3,(path.tail n).trans d⟩
  exact ⟨t,L,q,rho_le_of_path t (term n) d,l,r⟩

#print axioms stages

end Seed

end OneY.WeakTR
