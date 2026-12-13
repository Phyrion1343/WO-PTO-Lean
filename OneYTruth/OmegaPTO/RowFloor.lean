import OneYTruth.OmegaPTO.RowSaturation
import OneYTruth.OmegaPTO.RowGraft

/-! Realization of the first row of every coefficient block. The bottom
is native row 1, so a requested all-zero row has to be handled by the
bottom witness rather than by admitting the phantom. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

variable {F : Frame} {u : F.Node} {x y : Fin F.width}
  {a b : Row} {d e : Nat}

theorem bump_degree (eq : Row.bump a d = Row.bump b e) : d = e := by
  rcases Nat.lt_trichotomy d e with lt|same|gt
  · have w := congrArg (fun r => Row.coeff r d) eq
    rw [Row.coeff_bump_at,Row.coeff_bump_low lt] at w
    omega
  · exact same
  · have w := congrArg (fun r => Row.coeff r e) eq
    rw [Row.coeff_bump_at,Row.coeff_bump_low gt] at w
    omega

theorem Segment.jump_eq {p : F.Node} (s : Segment F (Row.bump a d) p u) :
    Row.jump (F.height u) (F.height p) = d := bump_degree s.row

theorem Occurs.to_ready (n : F.Normal) (h : Occurs F x a) (l : (1 : Row) < a) :
    Ready F a x := by
  obtain ⟨v,c,_,rfl⟩ := h
  have lt := (bottom_height n x).trans_lt l
  obtain ⟨w,r,e,cw,_⟩ := real_lower_of_height_lt (w := bottom n x) n.toOrdered Nat.zero_lt_one lt
  obtain ⟨p,wp,_⟩ := n.upper_step _ _ r e
  have q := (n.above_row wp).symm.trans (aboveHeight_of_upper e)
  rw [← q,← c,← cw]
  exact ready_bump n r _

theorem floor_of_jump (n : F.Normal) (r : Real u)
    (h : Row.jump a (F.height u) ≤ d) (z : ∀ i, i < d → a.coeff i = 0)
    (one : (1 : Row) ≤ a) : Occurs F u.1 a := by
  generalize e : u.2.val = k
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    by_cases high : 1 < u.2.val
    · obtain ⟨v,rv,vu,cv,iv⟩ := lower_exists n high
      obtain ⟨p,_,row,_⟩ := n.upper_step _ _ rv vu
      let j := Row.jump (F.height v) (F.height p)
      change F.height u = Row.bump (F.height v) j at row
      rcases lt_or_ge j d with l|l
      · rw [← cv]
        apply ih _ (iv.trans_eq e) rv _ rfl
        apply Row.jump_le_iff.mpr
        intro i le
        rw [Row.jump_le_iff.mp h i le,row,Row.coeff_bump_high (l.trans_le le)]
      · refine ⟨u,rfl,r,Row.ext ?_⟩
        intro i
        rcases lt_or_ge i d with lt|le
        · rw [z i lt,row,Row.coeff_bump_low (lt.trans_le l)]
        · exact (Row.jump_le_iff.mp h i le).symm
    · have same : u = bottom n u.1 := by
        rcases u with ⟨c,k⟩
        exact congrArg (Sigma.mk c) (Fin.ext (le_antisymm (le_of_not_gt high) r : k.val = 1))
      refine ⟨u,rfl,r,le_antisymm (((congrArg F.height same).trans (bottom_height _ _)).le.trans ?_) ?_⟩
      · exact one
      · apply Row.le_of_coeff_le
        intro i
        rcases lt_or_ge i d with lt|le
        · rw [z i lt]; exact Nat.zero_le _
        · exact (Row.jump_le_iff.mp h i le).le

theorem Occurs.all_coefficients (h : Occurs F x b) (n : F.Normal)
    (s : Stem d a b) (l : a.coeff d ≤ b.coeff d)
    (z : ∀ i, i < d → a.coeff i = 0) (one : (1 : Row) ≤ a) : Occurs F x a := by
  obtain ⟨u,c,r,rfl⟩ := h
  obtain ⟨v,cv,rv,t,e⟩ := coefficient_exists n r s l one
  rw [← c,← cv]
  apply floor_of_jump n rv _ z one
  apply Row.jump_le_iff.mpr
  intro i hi
  rcases lt_or_eq_of_le hi with lt|rfl
  · exact t i lt
  · exact e

theorem Path.at_bottom (s : Path F a x y) (n : F.Normal) : Path F (Row.bump 1 0) x y := by
  have ready : Ready F (Row.bump 1 0) x :=
    ⟨bottom n x,rfl,bottom_below n x,0,by rw [bottom_height]⟩
  obtain ⟨_,_,_,_,h⟩ := s.segment n
  have l := (one_le_height n.toOrdered h.child.real).trans_lt h.child.lt
  have le : Row.bump 1 0 ≤ a :=
    (Row.bump_mono_exponent _ (Nat.zero_le _)).trans (Row.bump_last_le l)
  rcases lt_or_eq_of_le le with lt|eq
  · exact s.descend n ready lt
  · exact eq.symm ▸ s

end OmegaY.PTO

#print axioms OmegaY.PTO.Occurs.all_coefficients
#print axioms OmegaY.PTO.Path.at_bottom

