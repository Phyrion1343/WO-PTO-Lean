import OneYTruth.OmegaPTO.RowNative

/-! The entire executable payment produces a re-reading map for the
right copy. Neither the support bound nor strict selectors are assumed
to hold after a step. Both are derived from the actual execution. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

theorem right_occurs (l : x.val < front.length) (o : Occurs F x a) :
    Occurs G (r.rightCol x) (r.rightRow x a) := by
  obtain ⟨z,u,cu,g,e,t⟩ := r.site l o
  obtain ⟨cz,ez⟩ := r.site_read t g cu e
  exact ⟨z,cz,t.real g,ez⟩

theorem right_last (l : x.val < front.length) (o : LastRow F d x a) :
    LastRow G d (r.rightCol x) (r.rightRow x a) := by
  obtain ⟨z,u,cu,g,e,t⟩ := r.site l o.occurs
  obtain ⟨cz,ez⟩ := r.site_read t g cu e
  have b := r.sharedRed.below (build_normal_of_success ha).toOrdered
    (build_normal_of_success r.prep.reduced_build).toOrdered l o cu g e
  refine ⟨z,cz,ez,?_⟩
  rw [← ez]
  rw [← e] at b
  exact t.below r.rootPaths b

theorem right_path (l : y.val < front.length) (ox : LastRow F d x a) (oy : LastRow F d y b)
    (eq : Row.bump b d = Row.bump a d) (path : Path F (Row.bump a d) x y) :
    Row.bump (r.rightRow y b) d = Row.bump (r.rightRow x a) d ∧
      Path G (Row.bump (r.rightRow x a) d) (r.rightCol x) (r.rightCol y) := by
  have n := build_normal_of_success ha
  have nr := build_normal_of_success r.prep.reduced_build
  have lx : x.val < front.length := lt_trans (path.lt n.toOrdered) l
  obtain ⟨z,u,cu,g,e,t⟩ := r.site lx ox.occurs
  obtain ⟨k,v,cv,f,h,s'⟩ := r.site l oy.occurs
  obtain ⟨cz,ez⟩ := r.site_read t g cu e
  obtain ⟨ck,ek⟩ := r.site_read s' f cv h
  have bu := r.sharedRed.below n.toOrdered nr.toOrdered lx ox cu g e
  have bv := r.sharedRed.below n.toOrdered nr.toOrdered l oy cv f h
  rw [eq] at bv
  obtain ⟨i,j,ci,cj,p⟩ := r.sharedRed.path n nr path l
  obtain ⟨er,q⟩ := t.path s' r.rootPaths p (Fin.ext (cu.trans ci.symm))
    (Fin.ext (cv.trans cj.symm)) bu bv
  rw [← ez,← ek,← cz,← ck]
  exact ⟨er.symm,q⟩

theorem right_dim (ev : s.val = front ++ [last]) (h : MountainKeyDimension A K) :
    MountainKeyDimension r.B K :=
  expandDiagram_key_dimension r.prep.initial_build (r.dimension ev h) r.block.diagram

noncomputable def readdress (ev : s.val = front ++ [last]) (h : MountainKeyDimension A K) :
    Readdress F G K front.length where
  source := build_normal_of_success ha
  target := build_normal_of_success r.run
  col := r.rightCol
  row := r.rightRow
  mono := r.right_mono
  occurs := r.right_occurs
  band := by
    intro x a l o
    obtain ⟨z,u,cu,g,e,t⟩ := r.site l o
    rw [← (r.site_read t g cu e).2,t.band (r.dimension ev h),e]
  stem := by
    intro x a l o i hi
    obtain ⟨z,_,_,e⟩ := r.right_occurs l o
    rw [← e]
    exact r.right_dim ev h z i hi
  last := r.right_last
  path := r.right_path

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.readdress

