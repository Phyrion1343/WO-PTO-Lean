import OneYTruth.OmegaPTO.PublicSeed
import OmegaY.Expansion.ActualIteratedHighestBoundary
import OmegaY.Expansion.ActualLowHighRootCorrection
import OmegaY.Expansion.PreservedEventDepth

/-!
# The adjacent degree-K edges of the initial expansion

Each copy uses the recorded reference of the bad root. The highest
boundary theorem identifies this particular reference with a terminal
node at the preceding column. Preservation through the final pop then
turns the stored edge into a genuine parent in the canonical result.
-/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

variable {K i N : Nat}

def Edge (F : Frame) (K i : Nat) : Prop :=
  ∃ u v : F.Node, u.1.val = i+1 ∧ v.1.val = i ∧ F.P u = some v ∧
    Row.jump (F.height u) (F.height v) = K ∧ F.upper v = none

private theorem of_raw {A B : Mountain} (s : PreservesColumns A B) (n : (Frame.ofMountain B).Normal)
    {u v : (Frame.ofMountain A).Node} (r : Real u) (c : u.1.val = i+1) (d : v.1.val = i)
    (h : (Frame.ofMountain A).rawParent u = some v)
    (j : Row.jump ((Frame.ofMountain A).height u) ((Frame.ofMountain A).height v) = K)
    (t : (Frame.ofMountain A).upper v = none) :
    Edge (Frame.ofMountain B) K i :=
  ⟨s.mapNode u,s.mapNode v,(s.mapNode_column u).trans c,(s.mapNode_column v).trans d,
    (n.rawParent_eq_P (s.mapNode_real r)).symm.trans (s.mapNode_rawParent h),
    by rw [s.mapNode_height,s.mapNode_height,j],s.mapNode_upper_none t⟩

variable (p : Preparation [1] (K+3)) (l : 1 < K+3)

theorem width (N : Nat) : (Frame.ofMountain (p.spliceMountain l N)).width = N+1 := by
  change (p.spliceMountain l N).size = _
  rw [p.spliceMountain_size,Splice.blockWidth,root_col p]
  simp [Nat.add_comm]

theorem normal (N : Nat) : (Frame.ofMountain (p.spliceMountain l N)).Normal :=
  expandDiagram_normal (build_success_legal p.initial_build) (p.expandDiagram_eq_spliceMountain_all l N)

theorem edge (h : i < N) : Edge (Frame.ofMountain (p.spliceMountain l N)) K i := by
  obtain ⟨g⟩ := p.root_geometry l
  obtain ⟨u,v,cu,ru,hp,rv,j,t⟩ := source p g
  have cv : v.1.val = p.root.column := congrArg Ref.column rv
  have s := Helpers.persists p l h
  cases i with
  | zero =>
    rw [p.physicalBlock_zero] at s
    exact of_raw s (normal p l N) ru cu (cv.trans (root_col p))
      (((build_normal_of_success p.reduced_build).rawParent_eq_P ru).trans hp) j t
  | succ i =>
    obtain ⟨_,_,_,state,history⟩ := p.physicalBlock_step_history l i
    have rt : p.root.column < u.1.val := by rw [cu,root_col p]; exact Nat.zero_lt_one
    obtain ⟨copy⟩ := state.prior_effective_occurrence history l rt u.1.isLt
    obtain ⟨ep,q⟩ := state.recorded_root_parent_exists history l
      (p.physicalBlock_run l i) hp cv u.1.isLt copy
    have hr := q.rawParent copy.keyNode_ref ep.keyNode_ref
    refine of_raw s (normal p l N) (copy.keyNode_real ru) ?_ ?_ hr ?_ ?_
    · rw [copy.keyNode_column,cu,p.reduced_block_width,root_col p]
      simp [Nat.add_comm]
    · rw [show ep.keyNode.1.val = ep.reference.column from congrArg Ref.column ep.keyNode_ref,
        ep.reference_column,p.physicalBlock_size,Nat.add_sub_cancel,Splice.blockWidth,root_col p]
      simp [Nat.add_comm]
    · exact (copy.raw_parent_jump l
        (state.raw_invariants_of_start_run history l (p.physicalBlock_run l i)).1 hp hr).trans j
    · obtain ⟨terminal,e,_,_,_,top,_⟩ := p.blocks_parentless_highest_of_run l
        (p.physicalBlock_run l i) g (root_none p g)
      have eq : ep.keyNode = state.start_preserved.mapNode terminal := by
        apply Executable.ref_injective
        rw [ep.keyNode_ref,state.start_preserved.mapNode_ref]
        exact Except.ok.inj ((ep.below_of_at_badRoot l (congrArg Ref.index rv)).symm.trans e)
      rw [eq]
      exact state.start_preserved.mapNode_upper_none top

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.edge
