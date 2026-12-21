import OneYTruth.WeakTR.VirtualBounds
import OneYTruth.WeakTR.ReadRound

/-! Computable virtual frames with an extra endpoint. On genuine cold moves they read the exact physical parents and terminal charges. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed
noncomputable def rootCol (m i : ℕ) := ((atRoot m i).getD (0,0,0)).2.2
noncomputable def jump (m i b : ℕ) := b * (width m i-1-rootCol m i)
noncomputable def stop (m i b : ℕ) := width m i-1+jump m i b
noncomputable def gate (m i b : ℕ) := rootCol m i+jump m i b
noncomputable def legAt (m i b r y : ℕ) :=
  if y < stop m i b then
    Chart.up (Chart.row (Chart.initial (Chart.compute (state m i) b)) r).2 y
  else
    (atPar m i r (width m i-1)).map (fun x => if x < rootCol m i then x else x+jump m i b)

variable {b k c : ℕ}
theorem hit_col (a : Hit (expr m i) 0 k c) : rootCol m i = c := by
  have u : 0 < width m i := by
    have := cut_left a
    unfold width
    unfold last at *
    omega
  rw [rootCol,(atRoot_iff u).mpr a]
  rfl

theorem stop_eq (a : Hit (expr m i) 0 k c) (b : ℕ) :
    stop m i b = Cold.finish a b := by
  rw [stop,jump,hit_col a,Cold.finish,Cold.move a (cut_left a).le]
  rfl

theorem gate_eq (a : Hit (expr m i) 0 k c) (b : ℕ) :
    gate m i b = column a b c := by
  rw [gate,jump,hit_col a,Cold.move a le_rfl]
  rfl

theorem legAt_eq (a : Hit (expr m i) 0 k c) (b r y : ℕ) :
    legAt m i b r y = Cold.frame a b r y := by
  have u : width m i-1 < width m i := by
    have := cut_left a
    unfold width
    unfold last at *
    omega
  rw [legAt,stop_eq a,Cold.frame,atPar_eq u,← reads,Chart.compute_eq,jump,hit_col a]
  split
  · next v =>
    rw [Cold.finish_eq] at v
    exact ((Chart.initial_ok _).rows r).edges _ v
  rfl

theorem rootCol_pr (m : ℕ) : Primrec (rootCol m) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.option_getD.comp (atRoot_pr m) (Primrec.const _)))
theorem jump_pr (m : ℕ) : Primrec₂ (jump m) :=
  Primrec₂.mk (Primrec.nat_mul.comp Primrec.snd ((Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (width_pr m) (Primrec.const 1)) (rootCol_pr m)).comp Primrec.fst))
theorem stop_pr (m : ℕ) : Primrec₂ (stop m) :=
  Primrec₂.mk (Primrec.nat_add.comp
    ((Primrec.nat_sub.comp (width_pr m) (Primrec.const 1)).comp Primrec.fst)
    ((jump_pr m).comp Primrec.fst Primrec.snd))
theorem gate_pr (m : ℕ) : Primrec₂ (gate m) :=
  Primrec₂.mk (Primrec.nat_add.comp ((rootCol_pr m).comp Primrec.fst)
    ((jump_pr m).comp Primrec.fst Primrec.snd))

theorem legAt_pr {α : Type} [Primcodable α] {p q r y : α → ℕ} (m)
    (a : Primrec p) (d : Primrec q) (l : Primrec r) (t : Primrec y) :
    Primrec fun z => legAt m (p z) (q z) (r z) (y z) := by
  unfold legAt
  refine Primrec.ite (Primrec.nat_lt.comp t ((stop_pr m).comp a d)) ?_ ?_
  · exact Chart.up_pr.comp (Primrec.snd.comp (Chart.row_pr.comp
      (Chart.initial_pr.comp (Chart.compute_pr.comp ((state_list m).comp a) d)) l)) t
  apply Primrec.option_map (atPar_pr m a l ((Primrec.nat_sub.comp (width_pr m) (Primrec.const 1)).comp a))
  exact Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp Primrec.snd
    (((rootCol_pr m).comp a).comp Primrec.fst)) Primrec.snd
    (Primrec.nat_add.comp Primrec.snd (((jump_pr m).comp a d).comp Primrec.fst)))

#print axioms legAt_eq
#print axioms legAt_pr
end Script

end OneY.WeakTR
