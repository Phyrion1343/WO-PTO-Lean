import OneYTruth.OmegaPTO.StaticSeed

/-! Column induction on the actual output, using every effective,
marker and reference-gap origin. This avoids a computation of the
entire fast growing numerical second coordinate. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

variable {M : Mountain} {K n : Nat} {p : Preparation [1] (K+3)}

theorem seed_source {C : Column} {c i : Nat} {a : Cell}
    (col : p.reduced[c]? = some C) (read : C[i]? = some a) :
    Small K (c+1) a.row ∧ Row.coeff a.row K ≤ Row.coeff 1 K + 1 := by
  obtain ⟨u,r,e⟩ := Canonical.frame_node_of_cellAt
    (show Canonical.cellAt p.reduced ⟨c,i⟩ = .ok a from cellAt_ok_iff.mpr ⟨C,col,read⟩)
  have eq : u.1.val = c := congrArg Ref.column r
  rw [← eq,← e]
  exact reduced_seed_small p u

private theorem seed_target {u : (Frame.ofMountain M).Node}
    (a : CopiedNodeOrigin p M u)
    (ih : ∀ w : (Frame.ofMountain M).Node, w.1.val < u.1.val →
      Small K (w.1.val+1) ((Frame.ofMountain M).height w))
    {m : Ref} (hm : m ∈ a.data.bucket) :
    Small K (u.1.val) (a.data.marker_data m hm).targetCell.row := by
  let d := a.data.marker_data m hm
  let c := d.sourceParent.column + a.block * (p.reduced.size - 1 - p.root.column)
  have before : c < a.before.size := (Array.getElem?_eq_some_iff.mp d.parent_nodes).1
  have low : c < u.1.val := before.trans_eq a.target_column
  have read : Canonical.cellAt M ⟨c,d.targetIndex⟩ = .ok d.targetCell := by
    rw [a.preserved.cellAt (by change c < (a.before.push a.column).size; simp; omega),
      cellAt_push_left before]
    exact cellAt_ok_iff.mpr ⟨d.parentNodes,d.parent_nodes,d.target_at⟩
  obtain ⟨w,r,e⟩ := Canonical.frame_node_of_cellAt read
  have eq : w.1.val = c := congrArg Ref.column r
  have b := ih w (eq.trans_lt low)
  change Small K _ d.targetCell.row
  rw [← e]
  exact b.mono le_rfl (eq.trans_lt low)

private theorem seed_copied {u : (Frame.ofMountain M).Node}
    (a : CopiedNodeOrigin p M u)
    (ih : ∀ w : (Frame.ofMountain M).Node, w.1.val < u.1.val →
      Small K (w.1.val+1) ((Frame.ofMountain M).height w)) :
    Small K (u.1.val+1) ((Frame.ofMountain M).height u) := by
  change Small K _ ((Frame.ofMountain M).cell u).row
  cases a.origin with
  | physicalMarker m hm c _ cr eq =>
    have h := seed_source a.source_read (a.data.marker_data m hm).current_at
    rw [← eq.1,cr]
    exact h.1.mono le_rfl (Nat.succ_le_succ
      (by rw [← a.target_column,← a.data.destination]; omega))
  | referenceGap m hm _ _ _ _ _ _ le =>
    exact (seed_target a ih hm).mono le (Nat.le_succ _)
  | effective i x r _ eq _ =>
    let d := a.data.marker_data r.marker r.marker_mem
    have tr := seed_target a ih r.marker_mem
    have sr := seed_source a.source_read r.source_at
    have mr := seed_source a.source_read d.current_at
    rw [← eq,r.output_row]
    change Small K (u.1.val + 1) (Row.lift d.current.row d.targetCell.row x.row)
    have le : d.current.row ≤ x.row := r.source_lower
    have j : Row.jump d.current.row x.row ≤ K+1 :=
      Row.jump_le_iff.mpr fun i l => (mr.1.1 i l).trans (sr.1.1 i l).symm
    constructor
    · intro i hi
      rw [Row.coeff_lift_high le (j.trans hi)]
      exact tr.1 i hi
    rw [Row.coeff_lift_at_or_above le j]
    have t : Row.coeff d.targetCell.row K ≤ u.1.val := tr.2
    by_cases z : r.marker.index = 0
    · have e : d.current = phantom := Option.some.inj (d.current_at.symm.trans
        (z.symm ▸ a.data.source_valid.phantom))
      have er : d.current.row = 0 := by rw [e]; rfl
      have tz : d.targetCell.row = 0 := a.data.target_zero r.marker_mem er
      have sc : a.sourceColumn ≤ u.1.val := by
        rw [← a.target_column,← a.data.destination]
        omega
      rw [tz,Row.coeff_zero]
      exact (Nat.zero_add _).le.trans
        ((Nat.sub_le _ _).trans (sr.1.2.trans (Nat.succ_le_succ sc)))
    have one : (1 : Row) ≤ d.current.row := by
      obtain ⟨m,rm,em⟩ := Canonical.frame_node_of_cellAt
        (show Canonical.cellAt p.reduced ⟨a.sourceColumn,r.marker.index⟩ = .ok d.current from
          cellAt_ok_iff.mpr ⟨a.data.sources,a.source_read,d.current_at⟩)
      rw [← em]
      apply one_le_height p.reduced_valid.toOrdered
      have ix : m.2.val = r.marker.index := congrArg Ref.index rm
      exact show 0 < m.2.val by omega
    have coeff := (mr.1.mono one le_rfl)
    have eq : Row.coeff 1 K ≤ Row.coeff d.current.row K :=
      Row.coeff_le_of_le_of_jump_le one
        (Row.jump_le_iff.mpr fun i l => (coeff.1 i l).trans (mr.1.1 i l).symm)
    have := sr.2
    omega

theorem seed_columns (p : Preparation [1] (K+3)) (last : 1 < K+3) (n : Nat)
    (u : (Frame.ofMountain (p.spliceMountain last n)).Node) :
    Small K (u.1.val+1) ((Frame.ofMountain (p.spliceMountain last n)).height u) := by
  let M := p.spliceMountain last n
  have run := p.expandDiagram_eq_spliceMountain_all last n
  generalize eq : u.1.val = j
  induction j using Nat.strongRecOn generalizing u with
  | ind j ih =>
    subst j
    have read := cellAt_of_frame_node M u
    by_cases pos : 0 < n
    · by_cases old : u.1.val < p.reduced.size
      · rw [(p.expandDiagram_reduced_preserved last pos run).cellAt old] at read
        obtain ⟨_,c,a⟩ := cellAt_ok_iff.mp read
        exact (seed_source c a).1
      obtain ⟨packet⟩ := p.copied_node_origin last pos run (node := u) (le_of_not_gt old)
      exact seed_copied packet (fun w lt => ih w.1.val lt w rfl)
    · have pr : PreservesColumns M p.reduced := by
        dsimp only [M,Preparation.spliceMountain]
        rw [show n = 0 by omega,p.physicalBlock_zero]
        exact PreservesColumns.pop_prefix _
      rw [← pr.cellAt u.1.isLt] at read
      obtain ⟨_,c,a⟩ := cellAt_ok_iff.mp read
      exact (seed_source c a).1

theorem seed_support (K n : Nat) {M : Mountain}
    (run : expandDiagram [1,K+3] n = .ok M) :
    MountainKeyDimension M K ∧ ∀ u : (Frame.ofMountain M).Node,
      Row.coeff ((Frame.ofMountain M).height u) K ≤ n+1 := by
  have last : 1 < K+3 := by omega
  obtain ⟨p⟩ := preparation_total [] _ (by simp) last
  have eq := Except.ok.inj (run.symm.trans (p.expandDiagram_eq_spliceMountain_all last n))
  subst M
  refine ⟨fun u => (seed_columns p last n u).1, fun u => (seed_columns p last n u).2.trans ?_⟩
  have col : u.1.val < (p.spliceMountain last n).size := u.1.isLt
  rw [p.spliceMountain_size] at col
  have r : p.root.column < 1 := p.root_before_last
  change u.1.val < 1 + n * (1 - p.root.column) at col
  rw [show p.root.column = 0 by omega,Nat.sub_zero,Nat.mul_one] at col
  omega

end OmegaY.PTO

#print axioms OmegaY.PTO.seed_support
