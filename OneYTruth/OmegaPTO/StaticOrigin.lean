import OneYTruth.OmegaPTO.StaticBoundary
import OmegaY.Expansion.ActualOrdinarySplice

/-! Provenance for every actual edge of a physical splice. In the
endpoint case the parent and template use the old block offset and the
child uses the new cut. In the internal case both columns move together. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

variable {F G : Frame} {K : Nat} {front : List Nat} {last : Nat} {p : Preparation front last}

structure FromEdge (h : F.Ordered) (h' : G.Ordered) (K : Nat) (e : RealStoredEdge F)
    (a : RealStoredEdge G) (μ : Nat → Nat) (y : Nat) : Prop where
  parent : e.parent.1.val = μ a.parent.1.val
  child : e.lower.1.val = y
  same : band K e = band K a
  key : Keys.eval (tail h K e) (fun c => c.val) ≤
    Keys.eval (tail h' K a) (fun c => μ c.val)

theorem tail_le (h : F.Ordered) (h' : G.Ordered) (K : Nat) (e : RealStoredEdge F)
    (a : RealStoredEdge G) (μ : Nat → Nat)
    (le : Keys.eval (e.keyTemplate h (K-1)) (fun c => c.val) ≤
      Keys.eval (a.keyTemplate h' (K-1)) (fun c => μ c.val)) :
    Keys.eval (tail h K e) (fun c => c.val) ≤
      Keys.eval (tail h' K a) (fun c => μ c.val) := by
  cases K with
  | zero => exact le_of_eq (funext fun i => Fin.elim0 i)
  | succ D => rw [tail_succ,tail_succ]; exact le

def move (p : Preparation front last) (block : Nat) : Nat → Nat :=
  copiedKeyColumn p.root.column (block * (front.length - p.root.column))

inductive Origin (g : RootGeometry p) (hLast : 1 < last) (K block : Nat)
    (e : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block+1)))) : Prop
  | kept (a : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast block)))
      (h : FromEdge (p.spliceMountain_valid hLast (block+1)).toOrdered
        (p.spliceMountain_valid hLast block).toOrdered K e a id a.lower.1.val)
  | internal (a : RealStoredEdge (Frame.ofMountain p.initial.pop))
      (h : FromEdge (p.spliceMountain_valid hLast (block+1)).toOrdered
        p.initial_valid.pop.toOrdered K e a (move p (block+1)) (move p (block+1) a.lower.1.val))
  | endpoint (a : g.LowerEdge)
      (h : FromEdge (p.spliceMountain_valid hLast (block+1)).toOrdered
        p.initial_valid.toOrdered K e a.val (move p block) (p.spliceMountain hLast block).size)

theorem origin (g : RootGeometry p) (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    (block : Nat) (e : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block+1)))) :
    Origin g hLast K block e := by
  rcases lt_trichotomy e.lower.1.val (p.spliceMountain hLast block).size with lt|eq|gt
  · let pres := p.spliceMountain_preserved_next hLast block
    obtain ⟨old,rfl⟩ := pres.storedEdge_preimage
      (p.spliceMountain_valid hLast (block+1)).toOrdered e lt
    refine .kept old ⟨pres.mapNode_column _,pres.mapNode_column _,?_,tail_le _ _ K _ _ _ ?_⟩
    · simp only [band,PreservesColumns.storedEdge,pres.mapNode_height]
    · exact (pres.storedEdge_key_eval (Label := Nat)
        (p.spliceMountain_valid hLast block).toOrdered
        (p.spliceMountain_valid hLast (block+1)).toOrdered old (K-1) (fun c => c.val)).le
  · cases boundary_origin p g hLast block e eq K s with
    | lower old b pa key =>
      exact .endpoint old ⟨pa,eq,b,tail_le _ _ _ _ _ _ key⟩
    | grafted old b col pa key =>
      refine .internal old ⟨?_,?_,b,tail_le _ _ _ _ _ _ key⟩
      · have good := (rawParent_column_lt p.initial_valid.pop.toOrdered old.parent_eq).trans_eq col
        rw [move,copiedKeyColumn,if_pos good,pa]
      · rw [eq, p.spliceMountain_size, move,copiedKeyColumn,col,if_neg (lt_irrefl _)]
        unfold Splice.blockWidth
        have := p.root_before_last
        rw [Nat.add_mul,Nat.one_mul]
        omega
  · have hRun := p.expandDiagram_eq_spliceMountain_all hLast (block+1)
    have hCopied : p.reduced.size ≤ e.lower.1.val := by
      rw [p.spliceMountain_size] at gt
      rw [p.reduced_size_eq]
      unfold Splice.blockWidth at gt
      omega
    obtain ⟨b,same⟩ := copied hLast s (by omega : 0 < block+1) hRun e hCopied
    obtain ⟨hb,hi⟩ := b.ordinary_coordinates gt
    let pres := p.initial_pop_preserved_reduced
    obtain ⟨old,he⟩ := pres.storedEdge_preimage p.reduced_valid.toOrdered b.source
      (hi.trans_eq p.initial_pop_size.symm)
    refine .internal old ⟨?_,?_,same.trans ?_,tail_le _ _ K _ _ _ ?_⟩
    · have col := b.parent_column
      rw [hb, p.reduced_block_width,← he] at col
      exact col.trans (congrArg (move p (block+1)) (pres.mapNode_column old.parent))
    · have col := b.child_column
      rw [hb, p.reduced_block_width,← he] at col
      exact col.trans (congrArg (move p (block+1)) (pres.mapNode_column old.lower))
    · rw [← he]
      simp only [band,PreservesColumns.storedEdge,pres.mapNode_height]
    · have key := b.key_le
      rw [hb,p.reduced_block_width,← he] at key
      exact key.trans_eq (pres.storedEdge_key_eval (Label := Nat)
        p.initial_valid.pop.toOrdered p.reduced_valid.toOrdered old (K-1)
        (fun c => move p (block+1) c.val))

end OmegaY.PTO

#print axioms OmegaY.PTO.origin
