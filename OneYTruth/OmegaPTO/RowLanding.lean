import OneYTruth.OmegaPTO.RowRelay
import OmegaY.Canonical.BottomLegs

/-! Synchronous lowering of the actual last column beside an interior
column. The preserved trace includes the Q search at every smaller
threshold. At a chosen endpoint we use it a final time to land on an
arbitrary internal ancestor. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical

variable {A B : Mountain} {β : Row} {d : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {a p u : (Frame.ofMountain A).Node} {z : (Frame.ofMountain B).Node}
  {x y : Fin (Frame.ofMountain A).width}

theorem bottom_shape {v : List Nat} {m : Mountain} (h : build v = .ok m)
    (n : (Frame.ofMountain m).Normal) (i : Fin (Frame.ofMountain m).width) :
    ((Frame.ofMountain m).cell (bottom n i)).left =
      if i.val = 0 then none else some ⟨i.val-1,0⟩ :=
  build_bottom_left h i (n.length_ge_two i)

structure Lower (A B : Mountain) (n : (Frame.ofMountain A).Normal)
    (m : (Frame.ofMountain B).Normal) (x : Fin (Frame.ofMountain A).width)
    (j : Fin (Frame.ofMountain B).width) (d : Nat) : Prop where
  shared : Shared A B j.val
  lt : x.val < j.val
  base : Relay (Frame.ofMountain A) (Frame.ofMountain B) d (bottom n x) (bottom m j)

variable {n : (Frame.ofMountain A).Normal} {m : (Frame.ofMountain B).Normal}
  {j : Fin (Frame.ofMountain B).width}

theorem lower_of_path {v w : List Nat} (ha : build v = .ok A) (hb : build w = .ok B)
    (s : Shared A B j.val) (e : y.val = j.val)
    (h : Path F (Row.bump 1 0) x y)
    (val : (G).value (bottom m j) + d = (F).value (bottom n x)) : Lower A B n m x j d := by
  refine ⟨s,(show x.val < y.val from h.lt n.toOrdered).trans_eq e,
    Nat.zero_lt_one, (bottom_height m j).trans (bottom_height n x).symm,val,?_⟩
  intro t l p r
  have probe := (h.bottom_segment n).hit.skip l r
  apply probe_shape n.toOrdered m.toOrdered (a := bottom n y) _ _ _ _ probe
  · exact fun i hi => s i (hi.trans_eq e)
  · exact e.le
  · rw [bottom_height,bottom_height]
  · rw [bottom_shape ha,bottom_shape hb,e]

theorem Lower.sync (s : Lower A B n m x j d)
    (c : u.1 = x) (r : Real u) (l : d < (F).value u) :
    ∃ z : (G).Node, z.1 = j ∧ z.2.val = u.2.val ∧ Relay F G d u z := by
  generalize e : u.2.val = i
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    by_cases hi : 1 < u.2.val
    · obtain ⟨a,ra,au,ca,ia⟩ := lower_exists n hi
      obtain ⟨p,hp,v,_,lv⟩ := upper_values n ra au
      obtain ⟨z,cz,iz,rz⟩ := ih a.2.val (ia.trans_eq e) (ca.trans c) ra (l.trans lv) rfl
      have val := rz.value
      have old := probe_tight n.toOrdered hp (t := (G).value z) (by omega) (by omega)
      obtain ⟨w,tw,zw⟩ := rz.send m.toOrdered old
      obtain ⟨z',zz⟩ := m.upper_of_parent zw
      obtain ⟨_,i1⟩ := upper_spec au
      obtain ⟨cz',i2⟩ := upper_spec zz
      obtain ⟨p',hp',_,_,lu⟩ := n.upper_step a u ra au
      have e1 := Option.some.inj (hp'.symm.trans hp)
      subst p'
      obtain ⟨w',hw',_,sub,lz⟩ := m.upper_step z z' rz.real zz
      have e2 := Option.some.inj (hw'.symm.trans zw)
      subst w'
      have newc := cz'.trans cz
      have col : u.1.val < z'.1.val := by rw [c,newc]; exact s.lt
      have row : (G).height z' = (F).height u := by
        rw [← aboveHeight_of_upper zz,← aboveHeight_of_upper au,
          m.above_row zw,n.above_row hp,tw.height,rz.row]
      refine ⟨z',newc,by omega,by unfold Real; omega,row,?_,?_⟩
      · rw [sub,tw.value]
        omega
      · intro t _ b hit
        exact probe_shape n.toOrdered m.toOrdered
          (fun _ lt => s.shared _ (lt.trans (by rw [c]; exact s.lt))) col.le row
          (lz.trans ((congrArg some tw.addr).trans lu.symm)) hit
    · have eq : bottom n x = u := by
        apply Executable.ref_injective
        change Ref.mk x.val 1 = Ref.mk u.1.val u.2.val
        unfold Real at r
        rw [← c,show u.2.val = 1 by omega]
      subst u
      exact ⟨bottom m j,rfl,e,s.base⟩

theorem Lower.land (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (val : (F).value u = d + (F).value p + 1) :
    ∃ z w t : (G).Node, z.1 = j ∧ z.2.val = u.2.val ∧
      Relay F G d u z ∧ Twin F G p w ∧ (G).P z = some w ∧ (G).upper z = some t ∧
      (G).height t = β ∧ (G).value t = 1 ∧ (G).upper t = none ∧ ((G).cell t).left = some (ref p) := by
  obtain ⟨z,cz,iz,rz⟩ := s.sync c h.child.real (by omega)
  have eq : (G).value z = (F).value p + 1 := by have := rz.value; omega
  have probe : Probe F u ((G).value z) p := by rw [eq]; exact h.hit
  obtain ⟨w,tw,zw⟩ := rz.send m.toOrdered probe
  obtain ⟨t,zt⟩ := m.upper_of_parent zw
  obtain ⟨w',hw,row,v,k⟩ := m.upper_step z t rz.real zt
  have e := Option.some.inj (hw.symm.trans zw)
  subst w'
  rw [rz.row,tw.height,h.row] at row
  rw [tw.value,eq,Nat.add_sub_cancel_left] at v
  refine ⟨z,w,t,cz,iz,rz,tw,zw,zt,row,v,?_,k.trans (congrArg some tw.addr)⟩
  cases ht : (G).upper t with
  | none => rfl
  | some a =>
    have rt : Real t := by unfold Real; rw [(upper_spec zt).2]; omega
    have l := m.upper_nontrivial t a rt ht
    omega

end OmegaY.PTO
#print axioms OmegaY.PTO.Lower.land

