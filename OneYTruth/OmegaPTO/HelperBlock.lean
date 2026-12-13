import OneYTruth.OmegaPTO.RowStep
import OneYTruth.OmegaPTO.RowBlock
import OmegaY.Expansion.RecordedRootFrontierProjection
import OmegaY.Expansion.ActualBlockSplice
import OmegaY.Expansion.BoundaryScalePaths
import OmegaY.Expansion.ActualHighRootPathDepth

/-! Raw parent paths in a completed block need not stay at the
bottom. First read them in the returned canonical frame, then use
row descent on each edge. -/
namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion

abbrev floorRow := Row.bump 1 0

def Ground (F : Frame) (a b : Nat) : Prop :=
  ∃ x y : Fin F.width, x.val = a ∧ y.val = b ∧ Path F floorRow x y

variable {F : Frame} {a b c : Nat} {u v : F.Node} {x y : Fin F.width}

theorem Ground.trans (p : Ground F a b) (q : Ground F b c) : Ground F a c := by
  obtain ⟨i,j,hi,hj,h⟩ := p
  obtain ⟨w,t,hw,ht,k⟩ := q
  exact ⟨_,_,hi,ht,h.trans ((Fin.ext (hw.trans hj.symm) : w = j) ▸ k)⟩

theorem Ground.lt (p : Ground F a b) (o : F.Ordered) : a < b := by
  obtain ⟨i,j,rfl,rfl,h⟩ := p
  exact h.lt o

theorem from_parent (n : F.Normal) (p : ParentPath F u v) (l : v.1 < u.1) :
    Path F floorRow v.1 u.1 := by
  induction p with
  | refl => exact (lt_irrefl _ l).elim
  | @cons u q v e t ih =>
    have s : Path F (F.aboveHeight u) q.1 u.1 := .one ⟨u,q,rfl,rfl,e,rfl⟩
    rcases t.eq_or_column_lt n.toOrdered with rfl|lt
    · exact s.at_bottom n
    · exact (ih lt).trans (s.at_bottom n)

theorem lower_parents (n : F.Normal) (p : Path F floorRow x y) :
    ParentPath F (bottom n y) (bottom n x) := by
  have inner {a b : Fin F.width} (e : Leg F floorRow a b) :
      F.P (bottom n b) = some (bottom n a) := by
    obtain ⟨s,t,rfl,rfl,h,k⟩ := e
    obtain ⟨hs,ht⟩ := parent_below n h k
    rw [← hs.unique (bottom_below n _) n.toOrdered rfl,
      ← ht.unique (bottom_below n _) n.toOrdered rfl]
    exact h
  induction p with
  | one e => exact .cons (inner e) (.refl _)
  | step _ e ih => exact .cons (inner e) ih

variable {A B : Mountain}

theorem raw_path (n : (Frame.ofMountain B).Normal) (s : PreservesColumns A B)
    {u v : (Frame.ofMountain A).Node} (r : Real u)
    (p : RawRefPath A (ref u) (ref v)) (l : v.1.val < u.1.val) :
    Ground (Frame.ofMountain B) v.1.val u.1.val := by
  have q := (p.preserve s).toParentPath n.toOrdered
    (bound:=B.size) (fun _ _ h => n.rawParent_eq_P h)
    (s.mapNode_ref u) (s.mapNode_ref v) (s.mapNode_real r) (s.mapNode u).1.isLt
  refine ⟨_,_,s.mapNode_column v,s.mapNode_column u,from_parent n q ?_⟩
  rw [Fin.lt_def,s.mapNode_column,s.mapNode_column]
  exact l

variable {front : List Nat} {last : Nat} (p : Preparation front last) (l : 1 < last)

noncomputable def boundary (p : Preparation front last) (i : Nat) :=
  Splice.blockWidth front.length p.root.column i

theorem boundary_lt (i : Nat) : boundary p i < boundary p (i+1) := by
  unfold boundary
  rw [Splice.blockWidth_succ]
  have := p.root_before_last
  omega

theorem persists {i j : Nat} (h : i < j) :
    PreservesColumns (p.physicalBlock l i) (p.spliceMountain l j) := by
  induction j,h using Nat.le_induction with
  | base => exact p.physicalBlock_preserved_next_graph l i
  | succ j _ ih => exact ih.trans (p.spliceMountain_preserved_next l j)

theorem advance {i j : Nat} (h : i+1 < j) (n : (Frame.ofMountain (p.spliceMountain l j)).Normal)
    {x y : Fin (Frame.ofMountain p.reduced).width} (cx : x.val = p.root.column)
    (cy : y.val = front.length) (t : Path (Frame.ofMountain p.reduced) floorRow x y) :
    Ground (Frame.ofMountain (p.spliceMountain l j)) (boundary p i) (boundary p (i+1)) := by
  obtain ⟨_,_,_,state,history⟩ := p.physicalBlock_step_history l i
  let m := build_normal_of_success p.reduced_build
  have u := lower_parents m t
  have rt : p.root.column < (bottom m y).1.val := cy.symm ▸ p.root_before_last
  obtain ⟨copy⟩ := state.prior_effective_occurrence history l rt y.isLt
  obtain ⟨ep,q⟩ := state.recorded_effective_path_to_root_exists history l
    (p.physicalBlock_run l i) u cx rt y.isLt copy
  have e : ep.keyNode.1.val = boundary p i := by
    rw [show ep.keyNode.1.val = ep.reference.column from congrArg Ref.column ep.keyNode_ref,
      ep.reference_column,p.physicalBlock_size,Nat.add_sub_cancel]
    rfl
  have f : copy.keyNode.1.val = boundary p (i+1) := by
    rw [show copy.keyNode.1.val = copy.outputRef.column from congrArg Ref.column copy.keyNode_ref,
      copy.source_column,p.reduced_block_width]
    change y.val + _ = _
    rw [cy]; rfl
  rw [← e,← f]
  apply raw_path n (persists p l h) (copy.keyNode_real (bottom_below m y).real)
  · rw [ep.keyNode_ref,copy.keyNode_ref]
    exact q
  · rw [e,f]
    exact boundary_lt p i

end OmegaY.PTO.Helpers
#print axioms OmegaY.PTO.Helpers.advance

