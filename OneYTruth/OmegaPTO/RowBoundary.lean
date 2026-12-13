import OneYTruth.OmegaPTO.RowCut

/-! The literal left branch under a real [1] copy. The new boundary
retains lower legs even when the old last column lacked the row of
the cut. At the cut itself, the residual value is exactly that of the
chosen ancestor, whose next subtraction (if any) is grafted verbatim. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical

theorem value_order {F : Frame} (n : F.Normal) {a u : F.Node}
    (r : Real a) (c : a.1 = u.1) (h : F.height a ≤ F.height u) : F.value u ≤ F.value a := by
  generalize e : u.2.val = i
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    rcases lt_or_eq_of_le h with l|l
    · obtain ⟨v,rv,vu,cv,iv⟩ := real_lower_of_height_lt n.toOrdered r l
      obtain ⟨_,_,_,_,d⟩ := upper_values n rv vu
      exact d.le.trans (ih _ (iv.trans_eq e) (c.trans cv.symm)
        (height_le_lower_of_lt_upper n.toOrdered vu c l) rfl)
    · rw [node_eq_of_column_height n.toOrdered c l]

variable {A B : Mountain} {β α : Row} {d k : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {x y c : Fin (Frame.ofMountain A).width} {p u : (Frame.ofMountain A).Node}
  {n : (Frame.ofMountain A).Normal} {m : (Frame.ofMountain B).Normal}
  {j : Fin (Frame.ofMountain B).width}

theorem Shared.leg (s : Shared A B k) (nf : (F).Normal) (mg : (G).Normal)
    (e : Leg F β x y) (l : y.val < k) :
    ∃ a b : Fin (G).width, a.val = x.val ∧ b.val = y.val ∧ Leg G β a b := by
  obtain ⟨u,p,rfl,rfl,hp,row⟩ := e
  obtain ⟨v,tv⟩ := s.twin l
  have search : Probe F u ((G).value v) p := by
    rw [tv.value]
    exact (P_iff nf.toOrdered).mp hp
  obtain ⟨w,tw,h⟩ := probe_shape nf.toOrdered mg.toOrdered
    (fun _ a => s _ (a.trans l)) tv.column.ge tv.height (congrArg Cell.left tv.cell) search
  have f := (P_iff mg.toOrdered).mpr h
  refine ⟨_,_,tw.column,tv.column,v,w,rfl,rfl,f,?_⟩
  rw [mg.above_row f,tv.height,tw.height,← nf.above_row hp,row]

theorem Shared.path (s : Shared A B k) (nf : (F).Normal) (mg : (G).Normal)
    (e : Path F β x y) (l : y.val < k) :
    ∃ a b : Fin (G).width, a.val = x.val ∧ b.val = y.val ∧ Path G β a b := by
  induction e with
  | one edge =>
    obtain ⟨a,b,ca,cb,h⟩ := s.leg nf mg edge l
    exact ⟨a,b,ca,cb,.one h⟩
  | step _ edge ih =>
    obtain ⟨a,b,ca,cb,h⟩ := ih (lt_trans (edge.lt nf.toOrdered) l)
    obtain ⟨v,w,cv,cw,f⟩ := s.leg nf mg edge l
    have eq : b = v := Fin.ext (cb.trans cv.symm)
    subst v
    exact ⟨a,w,ca,cw,.step h f⟩

theorem Lower.preserve_leg (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (l : d < (F).value u)
    (e : Leg F α y x) (a : α < β) :
    ∃ b : Fin (G).width, b.val = y.val ∧ Leg G α b j := by
  obtain ⟨v,w,rfl,cv,q,hv⟩ := e
  obtain ⟨t,vt⟩ := n.upper_of_parent q
  obtain ⟨rv,_⟩ := parent_below n q hv
  have rt : Real t := by unfold Real; rw [(upper_spec vt).2]; omega
  have tc : t.1 = u.1 := (upper_spec vt).1.trans (cv.trans c.symm)
  have ht : (F).height t = α := (aboveHeight_of_upper vt).symm.trans hv
  have vu := h.child.maximal n.toOrdered tc (ht.trans_lt a)
  have lt := l.trans_le (value_order n rt tc vu)
  obtain ⟨w',q',eq,_,dvt⟩ := upper_values n rv.real vt
  have ew := Option.some.inj (q'.symm.trans q)
  subst w'
  obtain ⟨z,cz,_,rz⟩ := s.sync cv rv.real (lt.trans dvt)
  have val := rz.value
  obtain ⟨b,tb,f⟩ := rz.send m.toOrdered
    (probe_tight n.toOrdered q (t := (G).value z) (by omega) (by omega))
  refine ⟨_,tb.column,z,b,rfl,cz,f,?_⟩
  rw [m.above_row f,rz.row,tb.height,← n.above_row q,hv]

theorem Lower.preserve_path (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (l : d < (F).value u)
    (e : Path F α y x) (a : α < β) :
    ∃ b : Fin (G).width, b.val = y.val ∧ Path G α b j := by
  cases e with
  | one edge =>
    obtain ⟨b,cb,f⟩ := s.preserve_leg c h l edge a
    exact ⟨b,cb,.one f⟩
  | step prev edge =>
    obtain ⟨b,cb,f⟩ := s.preserve_leg c h l edge a
    obtain ⟨r,w,cr,cw,g⟩ := s.shared.path n m prev (lt_trans (edge.lt n.toOrdered) s.lt)
    have ew : w = b := Fin.ext (cw.trans cb.symm)
    subst w
    exact ⟨r,cr,.step g f⟩

theorem Lower.graft (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (e : (F).value u = d + (F).value p) :
    ∃ z : (G).Node, z.1 = j ∧ z.2.val = u.2.val ∧ Relay F G d u z ∧
      (G).value z = (F).value p ∧ Below G β z ∧
      (∀ q v, (F).P p = some q → (F).upper p = some v →
        ∃ w r : (G).Node, Twin F G q w ∧ (G).P z = some w ∧ (G).upper z = some r ∧
          (G).cell r = (F).cell v) := by
  have pos := n.real_positive p h.parent.real
  obtain ⟨z,cz,iz,rz⟩ := s.sync c h.child.real (by omega)
  have eq : (G).value z = (F).value p := by have := rz.value; omega
  have send (q : (F).Node) (f : (F).P p = some q) :
      ∃ w, Twin F G q w ∧ (G).P z = some w := by
    apply rz.send m.toOrdered
    rw [eq]
    exact h.hit.skip le_rfl ((P_iff n.toOrdered).mp f)
  have row (q : (F).Node) (w : (G).Node) (f : (F).P p = some q)
      (tw : Twin F G q w) (zw : (G).P z = some w) :
      (G).aboveHeight z = (F).aboveHeight p := by
    have b := h.parent.barrier
    obtain ⟨v,pv⟩ := n.upper_of_parent f
    have ge : β ≤ (F).aboveHeight p := by rw [aboveHeight_of_upper pv]; exact b _ pv
    rw [m.above_row zw,rz.row,tw.height,Row.B_max (h.hit.low n.toOrdered)
      (P_height_le n.toOrdered f),h.row,← n.above_row f,max_eq_right ge]
  refine ⟨z,cz,iz,rz,eq,⟨rz.real,rz.row.trans_lt h.child.lt,?_⟩,?_⟩
  · intro r zr
    have val := m.upper_nontrivial z r rz.real zr
    obtain ⟨q,f⟩ := n.parent_exists (u := p) (by omega)
    obtain ⟨w,tw,zw⟩ := send q f
    obtain ⟨v,pv⟩ := n.upper_of_parent f
    rw [← aboveHeight_of_upper zr,row q w f tw zw,aboveHeight_of_upper pv]
    exact h.parent.barrier _ pv
  · intro q v f pv
    obtain ⟨w,tw,zw⟩ := send q f
    obtain ⟨r,zr⟩ := m.upper_of_parent zw
    obtain ⟨w',zw',_,vr,lr⟩ := m.upper_step _ _ rz.real zr
    obtain ⟨q',f',_,vv,lv⟩ := n.upper_step _ _ h.parent.real pv
    have ew := Option.some.inj (zw'.symm.trans zw)
    have eq' := Option.some.inj (f'.symm.trans f)
    subst w'
    subst q'
    have hr := row q w f tw zw
    rw [aboveHeight_of_upper zr,aboveHeight_of_upper pv] at hr
    rw [eq,tw.value,← vv] at vr
    rw [tw.addr,← lv] at lr
    refine ⟨w,r,tw,zw,zr,?_⟩
    change Cell.mk ((G).height r) ((G).value r) ((G).cell r).left =
      Cell.mk ((F).height v) ((F).value v) ((F).cell v).left
    rw [hr,vr,lr]

end OmegaY.PTO
#print axioms OmegaY.PTO.Lower.preserve_path
#print axioms OmegaY.PTO.Lower.graft

