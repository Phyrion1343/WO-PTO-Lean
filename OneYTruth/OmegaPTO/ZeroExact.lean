import OneYTruth.OmegaPTO.ZeroView
import OneYTruth.OmegaPTO.Theory

namespace OmegaY.PTO.Zero
open Fair OneY.PairPTO Ordinal
open scoped Ordinal

theorem View.rank {X : Type} [LinearOrder X] [WellFoundedLT X] {r : Nat} {W : Bands 0 r X}
    {v : Nat × Scores} (a : Acc (R 1) v) {b : X} {f : Nat → X} (h : View W v.1 v.2 b f) :
    a.rank ≤ typein ((· < ·) : X → X → Prop) b := by
  induction a generalizing b f with
  | intro v _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨w,p⟩
    obtain ⟨b',g,l,t⟩ := h.lower (m:=w.1) (E:=w.2) p
    exact Order.succ_le_iff.mpr ((ih w p t).trans_lt ((typein_lt_typein _).mpr l))

theorem rank_lt_mu (n : Nat) : roundRank (show 0 < 1 by decide) n < mu 0 (n+1) := by
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum 0 (n+1)).1
  obtain ⟨f,h⟩ := View.start W
  rw [← e]
  exact (View.rank (v:=OneY.PairPTO.start n) (round_accessible (by decide : 0 < 1) n) h).trans_lt
    (typein_lt_type _ _)

theorem exact_scale : scale 0 = seedRank 2 := by
  refine le_antisymm scale_le ((rounds_lub (show 0 < 1 by decide)).2 ?_)
  rintro _ ⟨n,rfl⟩
  exact (rank_lt_mu n).le.trans ((scale_lub _).1 ⟨n,rfl⟩)

theorem epsilon : ω ^ scale 0 = scale 0 := by
  rw [exact_scale]
  exact seed_fixed (show 0 < 1 by decide)

end OmegaY.PTO.Zero

#print axioms OmegaY.PTO.Zero.exact_scale

