import OneYTruth.OmegaPTO.RowNearest
import OneYTruth.OmegaPTO.StaticCopy
import OmegaY.Expansion.ActualCanonicalReconstruction
import OmegaY.Expansion.ActualIteratedHighestBoundary
import OmegaY.Expansion.ActualRootEndpointScale
import OmegaY.Expansion.FinalHighEventSampling

/-! The recorded full block behind a single actual [1] operation. The
image of every interior column survives removal of the final column. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr next)

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain}

structure OneBlock (p : Preparation front last) (B : Mountain) where
  pos : 1 < last
  full : Mountain
  refs : List Ref
  result : B = full.pop
  state : DynamicBlockState p 1 p.reduced refs p.reduced.size full
  history : CopyRunHistory p 1 p.reduced refs p.reduced.size full
  diagram : expandDiagram (front ++ [last]) 1 = .ok B

namespace OneBlock

theorem exists_run (p : Preparation front last) (pos : 1 < last) {t : Expr}
    (v : t.val = front ++ [last]) (h : build (next t 1).val = .ok B) :
    Nonempty (OneBlock p B) := by
  obtain ⟨full,run,_⟩ := p.blocks_total pos 1
  have diagram := p.expandDiagram_of_blocks pos (by decide) run
  have code := Dynamics.next_run t 1
  rw [v] at code
  have out : valuesOf full.pop = .ok (next t 1).val := by
    unfold expand at code
    rw [diagram] at code
    exact code
  have act := expandDiagram_reconstruct (build_success_legal p.initial_build) diagram out
  have eq := Except.ok.inj (h.symm.trans act)
  subst B
  rcases p.blocks_final_history_of_run pos run with ⟨bad,_⟩|⟨i,start,refs,e,hr,st,hist⟩
  · omega
  · obtain rfl : i = 0 := by omega
    have hstart : p.reduced = start := Except.ok.inj hr
    subst start
    exact ⟨⟨pos,full,refs,rfl,st,hist,diagram⟩⟩

variable (w : OneBlock p B)

theorem red_size (p : Preparation front last) : p.reduced.size = front.length + 1 := by
  simpa only [List.length_append,List.length_singleton] using build_size p.reduced_build

include w in
theorem size : B.size = front.length + (front.length - p.root.column) := by
  have hg := build_success_legal p.initial_build
  obtain ⟨output,h,legal⟩ := expand_total hg 1
  have out : valuesOf B = .ok output := by
    unfold expand at h
    rw [w.diagram] at h
    exact h
  have act := expandDiagram_reconstruct hg w.diagram out
  rw [build_size act,p.expand_length w.pos (by decide) h,one_mul]

include w in
theorem normal : (Frame.ofMountain B).Normal :=
  expandDiagram_normal (build_success_legal p.initial_build) w.diagram

include w in
theorem preserved : PreservesColumns p.reduced B :=
  p.expandDiagram_reduced_preserved w.pos (by decide) w.diagram

theorem no_blocks (p : Preparation front last) :
    (forIn (List.range 0) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok p.reduced := rfl

theorem raw : (Frame.ofMountain w.full).RawRowGeometry :=
  (w.state.raw_invariants_of_start_run w.history w.pos (no_blocks p)).1

theorem pop : PreservesColumns B w.full := by
  intro i hi
  have hi' : i < w.full.pop.size := by rw [← w.result]; exact hi
  exact (PreservesColumns.pop_prefix w.full i hi').trans
    (congrArg (fun C : Mountain => C[i]?) w.result.symm)

theorem in_result {u : (Frame.ofMountain p.reduced).Node} (l : u.1.val < front.length)
    (a : EffectiveCopyOccurrence p 1 p.reduced w.refs u w.full) :
    a.outputRef.column < B.size := by
  have col := a.source_column
  rw [red_size p,one_mul] at col
  rw [w.size]
  omega

theorem output {u : (Frame.ofMountain p.reduced).Node} (l : u.1.val < front.length)
    (a : EffectiveCopyOccurrence p 1 p.reduced w.refs u w.full) :
    ∃ z : (Frame.ofMountain B).Node, ref z = a.outputRef ∧
      (Frame.ofMountain B).cell z = a.read.outputCell := by
  apply Canonical.frame_node_of_cellAt
  exact (cellAt_eq_of_column_eq (w.pop _ (w.in_result l a)).symm).trans a.output_read

theorem pull_raw {z r : (Frame.ofMountain B).Node} (real : Real z)
    (edge : RawRefEdge w.full (ref z) (ref r)) :
    (Frame.ofMountain B).P z = some r := by
  obtain ⟨_,v,_,_,hv,lv,_⟩ := edge
  have read : cellAt B ⟨z.1.val,z.2.val+1⟩ = .ok v :=
    (cellAt_eq_of_column_eq (ref := ⟨z.1.val,z.2.val+1⟩) (w.pop _ z.1.isLt).symm).trans hv
  have g : RawRefEdge B (ref z) (ref r) :=
    ⟨_,_,_,cellAt_of_frame_node _ _,read,lv,cellAt_of_frame_node _ _⟩
  rw [← w.normal.rawParent_eq_P real]
  exact g.rawParent rfl rfl

theorem pull_jump {u v : (Frame.ofMountain p.reduced).Node}
    (a : EffectiveCopyOccurrence p 1 p.reduced w.refs u w.full)
    {z r : (Frame.ofMountain B).Node}
    (fz : ref z = a.outputRef) (h : (Frame.ofMountain p.reduced).P u = some v)
    (edge : RawRefEdge w.full (ref z) (ref r)) :
    Row.jump ((Frame.ofMountain B).height z) ((Frame.ofMountain B).height r) =
    Row.jump ((Frame.ofMountain p.reduced).height u) ((Frame.ofMountain p.reduced).height v) := by
  have eq : a.keyNode = w.pop.mapNode z :=
    Executable.ref_injective _ (a.keyNode_ref.trans (fz.symm.trans (w.pop.mapNode_ref z).symm))
  have parent := edge.rawParent (w.pop.mapNode_ref z) (w.pop.mapNode_ref r)
  rw [← eq] at parent
  have jump := a.raw_parent_jump w.pos w.raw h parent
  rwa [eq,w.pop.mapNode_height,w.pop.mapNode_height] at jump

end OneBlock
end OmegaY.PTO

#print axioms OmegaY.PTO.OneBlock.pull_jump

