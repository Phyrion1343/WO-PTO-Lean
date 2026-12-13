import OneYTruth.OmegaPTO.RowFinite

/-! A finite-height marker cannot cross omega at any successor payment.
If the cut is above omega, the immediate upper of the last finite
node in the root column is exactly omega. Its parent has finite height,
so this follows from the actual jump formula without a density premise. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

variable {J : Frame} {i : Fin J.width} {a b : Row}

theorem Technical.of_peak (n : J.Normal) (p : Peak J 0 i a) (h : Stem 0 1 a) :
    Technical J i a := by
  obtain ⟨b,k,e⟩ := p.finish n
  rw [bump_zero_inj e] at k
  exact ⟨k,finite_iff.mpr (Row.jump_le_iff.mpr fun m l =>
    (Row.jump_le_iff.mp (finite_iff.mp finite_base) _ l).trans (h _ l))⟩

theorem Occurs.omega (n : J.Normal) (o : Occurs J i a) (high : Row.power 1 ≤ a) :
    Occurs J i (Row.power 1) := by
  obtain ⟨t,h⟩ := Technical.exists_row n i
  obtain ⟨u,cu,rfl,l⟩ := h.last
  obtain ⟨v,cv,_,rfl⟩ := o
  have low : J.height u < Row.power 1 := h.low
  obtain ⟨z,uz,_⟩ := upper_in_column n.toOrdered (cu.trans cv.symm) (low.trans_le high)
  have le := l.barrier _ uz
  rw [← Row.bump_eq_of_jump_le (finite_iff.mp h.low)] at le
  obtain ⟨p,hp,row,_⟩ := n.upper_step _ _ l.real uz
  have j := (Row.jump_le_between (Row.zero_le _) (P_height_le n.toOrdered hp)
    (finite_iff.mp h.low)).2
  rw [Row.jump_comm] at j
  refine ⟨z,(upper_spec uz).1.trans cu,by unfold Real; rw [(upper_spec uz).2]; omega,
    le_antisymm ?_ le⟩
  rw [row,Row.B,Row.power,Row.bump_eq_of_jump_le (finite_iff.mp h.low)]
  exact Row.bump_mono_exponent _ j

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

theorem fenced (eq : β = Row.bump a 0) : r.Fenced := by
  rcases le_or_gt β (Row.power 1) with l|lt
  · exact .inl l
  have high : Row.power 1 ≤ a := le_of_not_gt fun g =>
    (lt.trans_eq eq).not_ge (finite_next g).le
  have e : (F).height r.p = a := by
    have q := r.segment.row.trans eq
    have j : Row.jump ((F).height r.u) ((F).height r.p) = 0 := bump_degree q
    apply bump_zero_inj
    rw [Row.B,Row.bump_eq_of_jump_le le_rfl,j] at q
    exact q
  exact .inr (Occurs.omega (build_normal_of_success ha) ⟨r.p,r.p_col,r.segment.parent.real,e⟩ high)

theorem finite_transport (eq : β = Row.bump b 0) (l : x.val < front.length) (o : Technical F x a) :
    Technical G (r.rightCol x) (r.rightRow x a) :=
  r.right_technical (r.fenced eq) l o

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.finite_transport

