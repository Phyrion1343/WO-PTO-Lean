import OneYTruth.OmegaPTO.RowCopy

/-! The entire upper suffix of the cut column, including incoming
fixed-row paths, is present at the boundary. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical
variable {A B : Mountain} {β α : Row} {d : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {x y : Fin (Frame.ofMountain A).width} {p u v : (Frame.ofMountain A).Node}
  {z : (Frame.ofMountain B).Node} {n : (Frame.ofMountain A).Normal}
  {m : (Frame.ofMountain B).Normal} {j : Fin (Frame.ofMountain B).width}

theorem next_identical (s : Shared A B j.val) (nf : (F).Normal) (mg : (G).Normal)
    (l : p.1.val < j.val) (cz : z.1 = j) (rp : Real p) (rz : Real z)
    (e : (G).cell z = (F).cell p) (a : (F).upper p = some v) :
    ∃ t : (G).Node, (G).upper z = some t ∧ (G).cell t = (F).cell v := by
  obtain ⟨q,hq,_,_,_⟩ := nf.upper_step p v rp a
  have value : (G).value z = (F).value p := congrArg Cell.value e
  have r : Probe F p ((G).value z) q := by rw [value]; exact (P_iff nf.toOrdered).mp hq
  have row : (G).height z = (F).height p := congrArg Cell.row e
  obtain ⟨w,tw,h⟩ := probe_shape nf.toOrdered mg.toOrdered
    (fun _ k => s _ (k.trans l)) (show p.1.val ≤ z.1.val by rw [cz]; exact l.le)
      row (congrArg Cell.left e) r
  have zw := (P_iff mg.toOrdered).mpr h
  obtain ⟨t,b⟩ := mg.upper_of_parent zw
  obtain ⟨w',hw,rt,vt,lt⟩ := mg.upper_step z t rz b
  obtain ⟨q',hq',rv,vv,lv⟩ := nf.upper_step p v rp a
  have ew := Option.some.inj (hw.symm.trans zw)
  have eq := Option.some.inj (hq'.symm.trans hq)
  subst w'
  subst q'
  rw [row,tw.height,← rv] at rt
  rw [value,tw.value,← vv] at vt
  rw [tw.addr,← lv] at lt
  refine ⟨t,b,?_⟩
  change Cell.mk ((G).height t) ((G).value t) ((G).cell t).left =
    Cell.mk ((F).height v) ((F).value v) ((F).cell v).left
  rw [rt,vt,lt]

theorem Lower.upper_suffix (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (e : (F).value u = d + (F).value p)
    (cv : v.1 = p.1) (hv : (F).height p < (F).height v) :
    ∃ t : (G).Node, t.1 = j ∧ Real t ∧ (G).cell t = (F).cell v := by
  have left : p.1.val < j.val := (h.hit.left n.toOrdered).trans (by rw [c]; exact s.lt)
  generalize ei : v.2.val = i
  induction i using Nat.strongRecOn generalizing v with
  | ind i ih =>
    obtain ⟨a,ra,av,ca,ia⟩ := real_lower_of_height_lt n.toOrdered h.parent.real hv
    have ap : a.1 = p.1 := ca.trans cv
    rcases lt_or_eq_of_le (height_le_lower_of_lt_upper n.toOrdered av cv.symm hv) with ha|ha
    · obtain ⟨w,cw,rw',eq⟩ := ih _ (ia.trans_eq ei) ap ha rfl
      obtain ⟨t,wt,same⟩ := next_identical s.shared n m (by rw [ap]; exact left) cw ra rw' eq av
      exact ⟨t,(upper_spec wt).1.trans cw,by unfold Real; rw [(upper_spec wt).2]; omega,same⟩
    · have eq := node_eq_of_column_height n.toOrdered ap ha.symm
      subst a
      obtain ⟨z,cz,_,_,_,_,next⟩ := s.graft c h e
      obtain ⟨q,f,_⟩ := n.upper_step p v h.parent.real av
      obtain ⟨_,t,_,_,zt,same⟩ := next _ _ f av
      exact ⟨t,(upper_spec zt).1.trans cz,by unfold Real; rw [(upper_spec zt).2]; omega,same⟩

theorem Lower.high_leg (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (e : (F).value u = d + (F).value p)
    (a : Leg F α y p.1) (ge : β ≤ α) :
    ∃ b : Fin (G).width, b.val = y.val ∧ Leg G α b j := by
  obtain ⟨v,q,rfl,cv,f,row⟩ := a
  obtain ⟨r,vr⟩ := n.upper_of_parent f
  have hr := (aboveHeight_of_upper vr).symm.trans row
  have cr := (upper_spec vr).1.trans cv
  have hi : (F).height p < (F).height r := h.parent.lt.trans_le (ge.trans hr.ge)
  have l : v.1.val < j.val := by
    rw [cv]
    exact (h.hit.left n.toOrdered).trans (by rw [c]; exact s.lt)
  rcases lt_or_eq_of_le (height_le_lower_of_lt_upper n.toOrdered vr cr.symm hi) with low|eq
  · obtain ⟨w,cw,_,id⟩ := s.upper_suffix c h e cv low
    have val : (G).value w = (F).value v := congrArg Cell.value id
    have probe : Probe F v ((G).value w) q := by rw [val]; exact (P_iff n.toOrdered).mp f
    have rrow : (G).height w = (F).height v := congrArg Cell.row id
    obtain ⟨b,tb,g⟩ := probe_shape n.toOrdered m.toOrdered
      (fun _ k => s.shared _ (k.trans l)) (show v.1.val ≤ w.1.val by rw [cw]; exact l.le)
        rrow (congrArg Cell.left id) probe
    have wb := (P_iff m.toOrdered).mpr g
    refine ⟨_,tb.column,w,b,rfl,cw,wb,?_⟩
    rw [m.above_row wb,rrow,tb.height,← n.above_row f,row]
  · have eqv := node_eq_of_column_height n.toOrdered cv eq.symm
    subst v
    obtain ⟨z,cz,_,_,_,_,next⟩ := s.graft c h e
    obtain ⟨b,r',tb,zb,zr,id⟩ := next _ _ f vr
    refine ⟨_,tb.column,z,b,rfl,cz,zb,?_⟩
    rw [aboveHeight_of_upper zr]
    exact (congrArg Cell.row id).trans hr

theorem Lower.high_path (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (e : (F).value u = d + (F).value p)
    (a : Path F α y p.1) (ge : β ≤ α) :
    ∃ b : Fin (G).width, b.val = y.val ∧ Path G α b j := by
  cases a with
  | one edge =>
    obtain ⟨b,cb,f⟩ := s.high_leg c h e edge ge
    exact ⟨b,cb,.one f⟩
  | step prev edge =>
    obtain ⟨b,cb,f⟩ := s.high_leg c h e edge ge
    have pj : p.1.val < j.val := (h.hit.left n.toOrdered).trans (by rw [c]; exact s.lt)
    obtain ⟨r,w,cr,cw,g⟩ := s.shared.path n m prev (lt_trans (edge.lt n.toOrdered) pj)
    have ew : w = b := Fin.ext (cw.trans cb.symm)
    subst w
    exact ⟨r,cr,.step g f⟩

theorem Lower.root_path (s : Lower A B n m x j d)
    (c : u.1 = x) (h : Segment F β p u) (e : (F).value u = d + (F).value p)
    (anc : Path F β p.1 x)
    (a : Path F α y p.1) :
    ∃ b : Fin (G).width, b.val = y.val ∧ Path G α b j := by
  rcases lt_or_ge α β with lt|ge
  · have r := n.real_positive p h.parent.real
    have more := anc.descend n (a.ready n).2 lt
    exact s.preserve_path c h (by omega) (a.trans more) lt
  · exact s.high_path c h e a ge

end OmegaY.PTO
#print axioms OmegaY.PTO.Lower.root_path
#print axioms OmegaY.PTO.Lower.high_path

