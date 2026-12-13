import OneYTruth.OmegaPTO.RowFence

/-! Last finite rows (the technical prices) are recomputed from
the current column. Higher payments with an actual omega in their
root column and all finite payments transport this data. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

def finiteHeight (a : Row) : Prop := a < Row.power 1

theorem finite_iff {a : Row} : finiteHeight a ↔ Row.jump 0 a ≤ 1 :=
  ⟨Row.jump_le_of_lt_bump (Row.zero_le _),Row.lt_cap_of_jump_le⟩

theorem finite_stem {a b : Row} (h : finiteHeight a) (g : finiteHeight b) : Stem 0 a b :=
  fun i hi => (Row.jump_le_iff.mp (finite_iff.mp h) i hi).symm.trans
    (Row.jump_le_iff.mp (finite_iff.mp g) i hi)

theorem finite_base : finiteHeight 1 := by
  apply finite_iff.mpr
  apply Row.jump_le_iff.mpr
  intro i l
  change Row.coeff 0 i = Row.coeff (1 : Nat) i
  rw [Row.coeff_nat,if_neg (by omega),Row.coeff_zero]

theorem finite_next {a : Row} (h : finiteHeight a) : finiteHeight (Row.bump a 0) := by
  apply finite_iff.mpr
  apply Row.jump_le_iff.mpr
  intro i l
  rw [Row.coeff_bump_high (show 0 < i from l)]
  exact Row.jump_le_iff.mp (finite_iff.mp h) _ l

structure Technical (F : Frame) (x : Fin F.width) (a : Row) : Prop where
  last : LastRow F 1 x a
  low : finiteHeight a

namespace Technical
variable {F : Frame} {x y : Fin F.width} {a b : Row}

theorem peak (h : Technical F x a) (o : F.Ordered) : Peak F 0 x a := h.last.peak o

theorem exists_row (n : F.Normal) (x : Fin F.width) : ∃ a, Technical F x a := by
  have o : Occurs F x 1 := ⟨bottom n x,rfl,Nat.zero_lt_one,bottom_height n x⟩
  obtain ⟨a,p,s⟩ := o.peak 0
  obtain ⟨b,h,e⟩ := p.finish n
  rw [bump_zero_inj e] at h
  exact ⟨a,h,finite_iff.mpr (Row.jump_le_iff.mpr fun i l =>
    (Row.jump_le_iff.mp (finite_iff.mp finite_base) _ l).trans (s _ l))⟩

theorem unique (h : Technical F x a) (g : Technical F x b) (o : F.Ordered) : a = b :=
  h.last.unique g.last o (Row.bump_eq_of_jump_le
    (Row.jump_le_iff.mpr fun i l => finite_stem h.low g.low i l))

theorem strict (h : Technical F x a) (g : Technical F y b) (n : F.Normal)
    (p : Path F (Row.bump a 0) x y) : Row.bump a 0 < Row.bump b 0 :=
  (finite_stem h.low g.low).bump_lt
    (Saturates.less ⟨h.peak n.toOrdered,p⟩ n (g.peak n.toOrdered) (finite_stem h.low g.low))

theorem large (h : Technical F x a) (o : F.Ordered) (occ : Occurs F x (Row.bump (Row.bump 1 0) 0)) :
    Row.bump (Row.bump 1 0) 0 < Row.bump a 0 := by
  refine lt_of_le_of_lt ?_ (Row.lt_bump _ _)
  obtain ⟨v,cv,_,e⟩ := occ
  obtain ⟨u,cu,rfl,g⟩ := h.last
  rw [← e]
  apply g.maximal o (cv.trans cu.symm)
  rw [← Row.bump_eq_of_jump_le (finite_iff.mp h.low),e]
  exact finite_next (finite_next finite_base)

end Technical

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

def Fenced (_ : RowStep s ha β c m) : Prop :=
  β ≤ Row.power 1 ∨ Occurs F c (Row.power 1)

theorem fence (h : r.Fenced) : OneBlock.Fence r.prep (Row.power 1) := by
  rcases h with l|g
  · exact .inl (r.cut.le.trans l)
  · obtain ⟨v,cv,_,e⟩ := r.sharedRed.occurs r.cut_lt g
    exact .inr ⟨v,cv.trans r.cut_column.symm,e⟩

theorem right_technical (h : r.Fenced) (l : x.val < front.length) (o : Technical F x a) :
    Technical G (r.rightCol x) (r.rightRow x a) := by
  obtain ⟨z,u,cu,g,e,t⟩ := r.site l o.last.occurs
  refine ⟨r.right_last l o.last,?_⟩
  rw [← (r.site_read t g cu e).2]
  exact t.fence (r.fence h) g (e.trans_lt o.low)

theorem technical_path (t : Technical F x a) (l : y.val < front.length)
    (p : Path F (Row.bump a 0) x y) :
    Path G (Row.bump (r.rightRow x a) 0) (r.rightCol x) (r.rightCol y) := by
  have n := build_normal_of_success ha
  exact (r.right_path l (t.last.lower (Nat.zero_le _)) ((p.ready n).2.succ n) rfl p).2

theorem technical_extra {z : Fin (F).width} (t : Technical F x a) (l : z.val < front.length)
    (p : Path F (Row.bump a 0) x y) (q : Path F (Row.bump a 0) y z) :
    Path G (Row.bump (r.rightRow x a) 0) (r.rightCol y) (r.rightCol z) := by
  have n := build_normal_of_success ha
  have low : y.val < front.length := lt_trans (q.lt n.toOrdered) l
  have uy := (q.ready n).1.succ n
  have eq := (r.right_path low (t.last.lower (Nat.zero_le _)) uy rfl p).1
  rw [← eq]
  exact (r.right_path l uy ((q.ready n).2.succ n) rfl q).2

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.technical_extra
#print axioms OmegaY.PTO.RowStep.right_technical

