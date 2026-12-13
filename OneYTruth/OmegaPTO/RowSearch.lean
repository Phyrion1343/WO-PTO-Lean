import OneYTruth.OmegaPTO.RowDescent
import OmegaY.Geometry.Decrement

/-! Fixed-threshold search along a genuine row path, including searches
which skip several successful intermediate parents. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

variable {F : Frame} {β : Row} {x y : Fin F.width} {u p q r : F.Node} {t : Nat}

def Probe (F : Frame) (u : F.Node) (t : Nat) (p : F.Node) : Prop :=
  ∃ q : F.Node, F.Q u = some q ∧ Hit F t q p

theorem Probe.skip (s : Probe F u (F.value p + 1) p)
    (l : t ≤ F.value p) (h : Probe F p t q) : Probe F u t q := by
  obtain ⟨a,qa,hit⟩ := s
  obtain ⟨b,qb,tail⟩ := h
  exact ⟨a,qa,hit.replace_tail (Nat.le.step l) (.next (fun m => not_lt_of_ge l m.2) qb tail)⟩

theorem Probe.real (s : Probe F u t p) (o : F.Ordered) : Real p := by
  obtain ⟨_,_,h⟩ := s
  exact real_of_value_pos o h.result.1

theorem Probe.left (s : Probe F u t p) (o : F.Ordered) : p.1.val < u.1.val := by
  obtain ⟨q,hq,h⟩ := s
  exact (h.column_le o).trans_lt (Q_column_lt o hq)

theorem Probe.low (s : Probe F u t p) (o : F.Ordered) : F.height p ≤ F.height u := by
  obtain ⟨q,hq,h⟩ := s
  exact (h.height_le o).trans (Q_height_le o hq)

theorem probe_tight (o : F.Ordered) (a : F.P u = some p)
    (l : F.value p < t) (r : t ≤ F.value u) : Probe F u t p := by
  obtain ⟨q,b,h⟩ := (P_iff o).mp a
  exact ⟨q,b,h.tighten r l⟩

structure Segment (F : Frame) (β : Row) (p u : F.Node) : Prop where
  parent : Below F β p
  child : Below F β u
  upper : F.aboveHeight u = β
  smaller : F.value p < F.value u
  row : Row.B (F.height u) (F.height p) = β
  hit : Probe F u (F.value p + 1) p

theorem segment_of_parent (n : F.Normal) (a : F.P u = some p) (e : F.aboveHeight u = β) :
    Segment F β p u := by
  obtain ⟨b,c⟩ := parent_below n a e
  have l := (P_value n.toOrdered a).2
  exact ⟨c,b,e,l,(n.above_row a).symm.trans e,probe_tight n.toOrdered a (Nat.lt_succ_self _) l⟩

theorem Segment.trans (s : Segment F β p q) (v : Segment F β q u)
    (o : F.Ordered) : Segment F β p u := by
  refine ⟨s.parent,v.child,v.upper,s.smaller.trans v.smaller,?_,v.hit.skip s.smaller s.hit⟩
  rw [Row.B_max (v.hit.low o) (s.hit.low o),v.row,s.row,max_self]

theorem Path.segment (s : Path F β x y) (n : F.Normal) :
    ∃ p u : F.Node, p.1 = x ∧ u.1 = y ∧ Segment F β p u := by
  induction s with
  | one e =>
    obtain ⟨u,p,c,d,a,b⟩ := e
    exact ⟨p,u,c,d,segment_of_parent n a b⟩
  | step _ e ih =>
    obtain ⟨p,q,c,d,h⟩ := ih
    obtain ⟨u,r,a,b,k,l⟩ := e
    have g := segment_of_parent n k l
    have eq := h.child.unique g.parent n.toOrdered (a.trans d.symm)
    subst r
    exact ⟨p,u,c,b,h.trans g n.toOrdered⟩

def bottom (n : F.Normal) (x : Fin F.width) : F.Node :=
  ⟨x,⟨1,n.length_ge_two x⟩⟩

theorem bottom_height (n : F.Normal) (x : Fin F.width) : F.height (bottom n x) = 1 :=
  n.bottom_row _ _

theorem bottom_below (n : F.Normal) (x : Fin F.width) :
    Below F (Row.bump 1 0) (bottom n x) := by
  refine ⟨Nat.zero_lt_one,?_,?_⟩
  · rw [bottom_height]; exact Row.lt_bump _ _
  intro v e
  obtain ⟨p,_,row,_⟩ := n.upper_step (bottom n x) _ Nat.zero_lt_one e
  rw [row, bottom_height, Row.B]
  exact Row.bump_mono_exponent _ (Nat.zero_le _)

theorem Path.bottom_segment (s : Path F (Row.bump 1 0) x y) (n : F.Normal) :
    Segment F (Row.bump 1 0) (bottom n x) (bottom n y) := by
  obtain ⟨p,u,c,d,h⟩ := s.segment n
  rw [← h.parent.unique (bottom_below n x) n.toOrdered c.symm,
      ← h.child.unique (bottom_below n y) n.toOrdered d.symm]
  exact h

theorem lower_exists (n : F.Normal) (h : 1 < u.2.val) :
    ∃ a : F.Node, Real a ∧ F.upper a = some u ∧ a.1 = u.1 ∧ a.2.val < u.2.val := by
  have l : F.height (bottom n u.1) < F.height u := n.rows_strict u.1 h
  exact real_lower_of_height_lt (w := bottom n u.1) n.toOrdered Nat.zero_lt_one l

theorem upper_values (n : F.Normal) (r : Real u) (e : F.upper u = some q) :
    ∃ p, F.P u = some p ∧ F.value u = F.value q + F.value p ∧
      F.height u < F.height q ∧ F.value q < F.value u := by
  obtain ⟨p,a,b,c,_⟩ := n.upper_step u q r e
  have d := P_value n.toOrdered a
  exact ⟨p,a,by omega,by rw [b]; exact Row.lt_B _ _,by omega⟩

theorem value_bottom_le (n : F.Normal) (r : Real u) : F.value u ≤ F.value (bottom n u.1) := by
  generalize h : u.2.val = i
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    by_cases l : 1 < u.2.val
    · obtain ⟨a,b,c,d,e⟩ := lower_exists n l
      obtain ⟨_,_,_,_,f⟩ := upper_values n b c
      exact f.le.trans (by rw [← d]; exact ih a.2.val (e.trans_eq h) b rfl)
    · have c : bottom n u.1 = u := by
        rcases u with ⟨j,k⟩
        have h1 : k.val = 1 := le_antisymm (le_of_not_gt l) r
        exact congrArg (Sigma.mk j) (Fin.ext h1.symm)
      rw [c]

end OmegaY.PTO

#print axioms OmegaY.PTO.Path.segment

