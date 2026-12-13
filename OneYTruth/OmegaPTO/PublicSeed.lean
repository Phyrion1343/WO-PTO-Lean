import OneYTruth.OmegaPTO.HelperBlock
import OneYTruth.OmegaPTO.RowFloor
import OneYTruth.OmegaPTO.StaticSeedBound

/-!
# The terminal edge of the decremented two-column seed

In a normal two-column mountain, every parent of a real node is the
unique real node in column zero. Thus subtraction is by one each time.
At value two the jump is exactly K, including when K is zero.
-/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

variable {F : Frame} {u : F.Node} {K : Nat}

theorem zero_none (n : F.Normal) (c : u.1.val = 0) : F.P u = none := by
  cases h : F.P u with
  | none => rfl
  | some w =>
    have : w.1.val < u.1.val := P_column_lt n.toOrdered h
    omega

theorem zero_index (n : F.Normal) (c : u.1.val = 0) (r : Real u) : u.2.val = 1 := by
  by_contra ne
  obtain ⟨v,rv,e,d,_⟩ := lower_exists n (u:=u) (by have : 0 < u.2.val := r; omega)
  obtain ⟨w,p,_⟩ := n.upper_step v _ rv e
  rw [zero_none n (d ▸ c)] at p
  contradiction

theorem zero_data (n : F.Normal) (c : u.1.val = 0) (r : Real u) :
    F.height u = 1 ∧ F.value u = 1 ∧ F.upper u = none := by
  have idx := zero_index n c r
  have e : u = bottom n u.1 := congrArg (Sigma.mk u.1) (Fin.ext idx)
  have ne : ¬1 < F.value u := by
    intro l
    obtain ⟨v,h⟩ := n.parent_exists l
    rw [zero_none n c] at h
    contradiction
  refine ⟨(congrArg F.height e).trans (bottom_height n _),
    le_antisymm (le_of_not_gt ne) (n.real_positive _ r),?_⟩
  cases ho : F.upper u with
  | none => rfl
  | some w => exact (ne (n.upper_nontrivial u _ r ho)).elim

theorem climb (n : F.Normal) (y : Fin F.width) (cy : y.val = 1)
    (by' : F.value (bottom n y) = K+2) (i : Nat) (le : i ≤ K) :
    ∃ u : F.Node, u.1 = y ∧ Real u ∧ F.value u + i = K+2 ∧ Row.jump (F.height u) 1 = i := by
  induction i with
  | zero =>
    exact ⟨bottom n y,rfl,Nat.zero_lt_one,by',by rw [bottom_height,Row.jump_self]⟩
  | succ i ih =>
    obtain ⟨u,c,r,v,j⟩ := ih (by omega)
    obtain ⟨w,e⟩ := n.upper_exists u r (by omega)
    obtain ⟨a,h,row,val,_⟩ := n.upper_step u w r e
    have lt : a.1.val < u.1.val := P_column_lt n.toOrdered h
    rw [c,cy] at lt
    obtain ⟨ha,va,_⟩ := zero_data n (show a.1.val = 0 by omega)
      (real_of_value_pos n.toOrdered (P_value n.toOrdered h).1)
    obtain ⟨cw,iw⟩ := upper_spec e
    refine ⟨w,cw.trans c,show 0 < w.2.val by omega,by omega,?_⟩
    rw [row,ha,Row.B,Row.bump_eq_of_jump_le (le_refl (Row.jump (F.height u) 1)),
      Row.jump_comm,Row.jump_bump,j]

variable (p : Preparation [1] (K+3))

theorem root_col : p.root.column = 0 := by
  have : p.root.column < 1 := p.root_before_last
  omega

theorem root_none (g : RootGeometry p) : (Frame.ofMountain p.initial).P g.rootNode = none :=
  zero_none (build_normal_of_success p.initial_build)
    ((congrArg Ref.column g.root_ref).trans (root_col p))

theorem source (g : RootGeometry p) :
    ∃ u v : (Frame.ofMountain p.reduced).Node, u.1.val = 1 ∧ Real u ∧
      (Frame.ofMountain p.reduced).P u = some v ∧ ref v = p.root ∧
      Row.jump ((Frame.ofMountain p.reduced).height u)
        ((Frame.ofMountain p.reduced).height v) = K ∧
      (Frame.ofMountain p.reduced).upper v = none := by
  let n := build_normal_of_success p.reduced_build
  obtain ⟨y,cy⟩ := last_col p.reduced_build
  obtain ⟨u,c,r,v,j⟩ := climb (K:=K) n y cy (final_bottom p.reduced_build n cy) K le_rfl
  obtain ⟨a,h⟩ := n.parent_exists (u:=u) (by omega)
  have lt : a.1.val < u.1.val := P_column_lt n.toOrdered h
  have e : u.1.val = 1 := c ▸ cy
  have z : a.1.val = 0 := by omega
  have ra := real_of_value_pos n.toOrdered (P_value n.toOrdered h).1
  obtain ⟨ha,_,t⟩ := zero_data n z ra
  refine ⟨u,a,e,r,h,?_,by rw [ha,j],t⟩
  have q := (congrArg Ref.column g.root_ref).trans (root_col p)
  have e' := zero_index (build_normal_of_success p.initial_build) q g.root_real
  rw [← g.root_ref]
  exact congrArg₂ Ref.mk (z.trans q.symm) ((zero_index n z ra).trans e'.symm)

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.source
