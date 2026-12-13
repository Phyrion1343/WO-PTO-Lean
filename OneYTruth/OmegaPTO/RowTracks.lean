import OneYTruth.OmegaPTO.RowRigid

/-! Fixed tracks across an arbitrary native cut. For a successor track
the alternatives are a cap at or below that track or occurrence of
the track in the cut column. These include the special issuing row
and both low finite tracks needed in repeated payments. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

variable {J : Frame} {v : Fin J.width} {α : Row}

theorem Ready.succ (h : Ready J (Row.bump α 0) v) (n : J.Normal) : LastRow J 0 v α := by
  obtain ⟨b,l,e⟩ := LastRow.of_ready n h
  rwa [bump_zero_inj e] at l

theorem Occurs.succ (h : Occurs J v (Row.bump α 0)) (n : J.Normal) (l : (1 : Row) ≤ α) :
    Occurs J v α := ((h.to_ready n (l.trans_lt (Row.lt_bump _ _))).succ n).occurs

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

def Stable (_ : RowStep s ha β c m) (a : Row) :=
  β ≤ Row.bump a 0 ∨ Occurs F c (Row.bump a 0)

theorem guard (h : r.Stable a) : OneBlock.Guard r.prep a := by
  rcases h with l|g
  · exact .inl (r.cut.le.trans l)
  · obtain ⟨v,cv,_,e⟩ := r.sharedRed.occurs r.cut_lt g
    exact .inr ⟨v,cv.trans r.cut_column.symm,e⟩

theorem stable_read (h : r.Stable a) (l : x.val < front.length) (o : Occurs F x a) :
    r.rightRow x a = a := by
  obtain ⟨z,u,cu,g,e,t⟩ := r.site l o
  exact (r.site_read t g cu e).2.symm.trans (t.guard (r.guard h) g e)

theorem stable_path (h : r.Stable a) (l : y.val < front.length)
    (p : Path F (Row.bump a 0) x y) :
    Path G (Row.bump a 0) (r.rightCol x) (r.rightCol y) := by
  have n := build_normal_of_success ha
  have lx : x.val < front.length := lt_trans (p.lt n.toOrdered) l
  have ox := (p.ready n).1.succ n
  have oy := (p.ready n).2.succ n
  have g := (r.right_path l ox oy rfl p).2
  rwa [r.stable_read h lx ox.occurs] at g


theorem stable_occurs (h : r.Stable a) (l : x.val < front.length) (on : 1 ≤ a)
    (o : Occurs F x (Row.bump a 0)) : Occurs G (r.rightCol x) (Row.bump a 0) := by
  have n := build_normal_of_success ha
  have nr := build_normal_of_success r.prep.reduced_build
  obtain ⟨v,cv,rv,ev⟩ := r.sharedRed.occurs l o
  obtain ⟨u,cu,ru,eu⟩ := r.sharedRed.occurs l (o.succ n on)
  obtain ⟨t,ut,le⟩ := upper_in_column nr.toOrdered (Fin.ext (cu.trans cv.symm))
    ((eu.trans_lt (Row.lt_bump _ _)).trans_eq ev.symm)
  obtain ⟨q,hp,row,_⟩ := nr.upper_step u t ru ut
  rw [row,Row.B,ev,← eu] at le
  have j := Nat.eq_zero_of_le_zero ((Row.bump_strictMono_exponent _).le_iff_le.mp le)
  obtain ⟨z,mz⟩ := r.block.total ru (cu.trans_lt l)
  obtain ⟨b,hb,e⟩ := mz.above r.rootPaths hp
  rw [j,mz.guard (r.guard h) ru eu] at e
  refine ⟨b,(upper_spec hb).1.trans (r.site_read mz ru cu eu).1,?_,e⟩
  unfold Real
  rw [(upper_spec hb).2]
  omega

theorem right_bottom (l : y.val < front.length) (p : Path F α x y) :
    Path G (Row.bump 1 0) (r.rightCol x) (r.rightCol y) := by
  have n := build_normal_of_success ha
  have q := p.at_bottom n
  have ox := (q.ready n).1.succ n
  have oy := (q.ready n).2.succ n
  exact (r.right_path l ox oy rfl q).2.at_bottom (build_normal_of_success r.run)

/-- The first successor track suffices to preserve both actual rows
of a registered column, even when the second upper node itself moves. -/
theorem right_short (cut : Occurs F c (Row.bump (Row.bump 1 0) 0))
    (l : x.val < front.length) (o : Occurs F x (Row.bump (Row.bump 1 0) 0)) :
    Occurs G (r.rightCol x) (Row.bump 1 0) ∧
      Occurs G (r.rightCol x) (Row.bump (Row.bump 1 0) 0) := by
  have tr := r.stable_occurs (.inr cut) l (Row.lt_bump _ _).le o
  exact ⟨tr.succ (build_normal_of_success r.run) (Row.lt_bump _ _).le,tr⟩

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.stable_path
#print axioms OmegaY.PTO.RowStep.right_short
#print axioms OmegaY.PTO.RowStep.right_bottom

