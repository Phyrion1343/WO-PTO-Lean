import OneYTruth.OmegaPTO.PublicStep

/-!
# Propagating the initial public rows

The terminal parent of each adjacent edge realizes the largest relevant
bump at that column. Row descent gives every smaller ready bump, with no
need to count the full set of coefficient vectors of the public rows.
-/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

variable {F : Frame} {K i N d : Nat} {x y : Fin F.width} {a : Row}

private theorem top_max {u v : F.Node} (n : F.Normal) (r : Real v) (t : F.upper v = none)
    (c : u.1 = v.1) : F.height u ≤ F.height v := by
  let b := max (F.height v) (F.height u)
  have h : Below F (Row.bump b 0) v := by
    refine ⟨r,(le_max_left _ _).trans_lt (Row.lt_bump _ _),?_⟩
    intro w e
    rw [t] at e
    contradiction
  exact h.maximal n.toOrdered c ((le_max_right _ _).trans_lt (Row.lt_bump _ _))

theorem Edge.paths (h : Edge F K i) (n : F.Normal) (cx : x.val = i) (cy : y.val = i+1)
    (ready : Ready F (Row.bump a d) x) (dk : d ≤ K) : Path F (Row.bump a d) x y := by
  obtain ⟨u,v,cu,cv,hp,j,t⟩ := h
  have vx := Fin.ext (cv.trans cx.symm)
  have path : Path F (Row.bump (F.height v) K) x y := by
    refine .one ⟨u,v,vx,Fin.ext (cu.trans cy.symm),hp,?_⟩
    rw [n.above_row hp,Row.B,j]
    exact Row.bump_eq_of_jump_le j.le
  have le : Row.bump a d ≤ Row.bump (F.height v) K := by
    obtain ⟨w,cw,_,e,eq⟩ := ready
    have l := top_max n (real_of_value_pos n.toOrdered (P_value n.toOrdered hp).1) t
      (cw.trans vx.symm)
    rw [eq]
    exact (Row.bump_monotone _ l).trans (Row.bump_mono_exponent _ ((bump_degree eq).symm.le.trans dk))
  rcases lt_or_eq_of_le le with l|e
  · exact path.descend n ready l
  · rw [e]; exact path

structure Supply (F : Frame) (K : Nat) : Prop where
  normal : F.Normal
  adjacent : ∀ i, i+1 < F.width → Edge F K i

namespace Supply
variable (s : Supply F K)
include s

theorem ready (lt : x < y) (q : Ready F (Row.bump a d) x) (dk : d ≤ K) :
    Path F (Row.bump a d) x y := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show x.val+1 ≤ y.val from lt)
  clear lt
  induction k generalizing y with
  | zero => exact (s.adjacent x.val (hk ▸ y.isLt)).paths s.normal rfl hk q dk
  | succ k ih =>
    let z : Fin F.width := ⟨x.val+1+k,by omega⟩
    have p := ih (y:=z) rfl
    have e : y.val = z.val+1 := hk
    exact p.trans ((s.adjacent z.val (e ▸ y.isLt)).paths s.normal rfl e (p.ready s.normal).2 dk)

theorem paths (lt : x < y) (o : Occurs F x a) (dk : d ≤ K) :
    Path F (Row.bump a d) x y := by
  obtain ⟨u,rfl,r,rfl⟩ := o
  exact s.ready lt (ready_bump s.normal r d) dk

theorem bottom_at (x : Fin F.width) : Occurs F x 1 :=
  ⟨bottom s.normal x,rfl,Nat.zero_lt_one,bottom_height s.normal x⟩

theorem propagate (h : ∀ x : Fin F.width, i ≤ x.val → Occurs F x a) (dk : d ≤ K)
    (y : Fin F.width) (hy : i+1 ≤ y.val) : Occurs F y (Row.bump a d) := by
  let x : Fin F.width := ⟨i,by omega⟩
  exact (s.paths (show x < y from hy) (h x le_rfl) dk).occurs s.normal

end Supply

variable {M : Mountain}

theorem supply (h : expandDiagram [1,K+3] N = .ok M) :
    (Frame.ofMountain M).width = N+1 ∧ Supply (Frame.ofMountain M) K := by
  have l : 1 < K+3 := by omega
  obtain ⟨p⟩ := preparation_total [] _ (by simp) l
  have e := Except.ok.inj (h.symm.trans (p.expandDiagram_eq_spliceMountain_all l N))
  subst M
  refine ⟨width p l N,normal p l N,?_⟩
  intro i hi
  rw [width p l N] at hi
  exact edge p l (Nat.lt_of_succ_lt_succ hi)

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.Supply.paths
#print axioms OmegaY.PTO.Public.supply
