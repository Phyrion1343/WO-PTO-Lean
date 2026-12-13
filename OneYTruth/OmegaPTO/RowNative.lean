import OneYTruth.OmegaPTO.RowAddress

/-! Access to real rows of the executable cut, indexed by the original
columns of the initial diagram. Before the cut these rows are unchanged. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

theorem Shared.occurs {A B : Mountain} {k : Nat} (h : Shared A B k)
    {x : Fin (Frame.ofMountain A).width} {a : Row}
    (l : x.val < k) (o : Occurs (Frame.ofMountain A) x a) :
    ∃ u : (Frame.ofMountain B).Node, u.1.val = x.val ∧ Real u ∧
      (Frame.ofMountain B).height u = a := by
  obtain ⟨v,rfl,r,rfl⟩ := o
  obtain ⟨u,g⟩ := h.twin l
  refine ⟨u,g.column,?_,g.height⟩
  unfold Real
  rw [show u.2.val = v.2.val from congrArg Ref.index g.addr]
  exact r

theorem Shared.below {A B : Mountain} {k : Nat} (h : Shared A B k)
    (n : (Frame.ofMountain A).Ordered) (t : (Frame.ofMountain B).Ordered)
    {x : Fin (Frame.ofMountain A).width} {a : Row} {d : Nat}
    (l : x.val < k) (o : LastRow (Frame.ofMountain A) d x a)
    {u : (Frame.ofMountain B).Node} (cu : u.1.val = x.val) (r : Real u)
    (e : (Frame.ofMountain B).height u = a) :
    Below (Frame.ofMountain B) (Row.bump a d) u := by
  obtain ⟨v,rfl,rfl,g⟩ := o
  refine ⟨r,e.trans_lt g.lt,?_⟩
  intro w uw
  by_contra! lt
  have c := (congrArg Fin.val (upper_spec uw).1).trans cu
  have rev : Shared B A k := fun i hi => (h i hi).symm
  obtain ⟨z,f⟩ := rev.twin (b := w) (c.trans_lt l)
  have le := g.maximal n (Fin.ext (f.column.trans c)) (f.height.trans_lt lt)
  have less : (Frame.ofMountain B).height u < (Frame.ofMountain B).height w := by
    obtain ⟨eq,hi⟩ := upper_spec uw
    rcases w with ⟨j,i⟩
    dsimp only at eq hi
    subst j
    exact t.rows_strict _ (show u.2.val < i.val by omega)
  exact (lt_irrefl _) (less.trans_le (f.height.symm.le.trans (le.trans e.ge)))

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

theorem cut_column : r.prep.root.column = c.val :=
  (congrArg Ref.column r.root).trans (congrArg Fin.val r.p_col)

include r in
theorem cut_lt : c.val < front.length :=
  r.cut_column.symm.trans_lt r.prep.root_before_last

theorem sharedRed : Shared A r.prep.reduced front.length :=
  fun _ l => build_changed_last_preserves_prefix ha r.prep.reduced_build l

noncomputable def block : OneBlock r.prep r.B :=
  Classical.choice (OneBlock.exists_run r.prep r.nontrivial r.values r.run)

theorem rootPaths : r.block.RootPaths := by
  intro α x y eq h
  have g : Shared r.prep.reduced A front.length := fun i l => (r.sharedRed i l).symm
  obtain ⟨u,v,hx,hy,p⟩ := g.path (build_normal_of_success r.prep.reduced_build)
    (build_normal_of_success ha) h (eq.trans_lt r.prep.root_before_last)
  have id : v = c := Fin.ext (hy.trans (eq.trans r.cut_column))
  subst v
  obtain ⟨b,hb,q⟩ := r.atRoot α u p
  exact ⟨b,r.j,hb.trans hx,r.boundary,q⟩

theorem dimension (ev : s.val = front ++ [last]) (h : MountainKeyDimension A K) :
    MountainKeyDimension r.prep.initial K := by
  have run := Dynamics.diagram_build s
  rw [ev] at run
  have key : Dynamics.KeyDimension s K := by
    unfold Dynamics.KeyDimension
    rw [Except.ok.inj (run.symm.trans ha)]
    exact h
  have kt := (Dynamics.Path.of_desc r.strict).key_dimension key
  have act := Dynamics.diagram_build r.t
  rw [r.values] at act
  rw [← Except.ok.inj (act.symm.trans r.prep.initial_build)]
  exact kt

def rightCol (x : Fin (F).width) : Fin (G).width :=
  if h : x.val < front.length then
    ⟨old c.val front.length x.val,by
      change _ < r.B.size
      rw [r.width]
      unfold old
      split <;> omega⟩
  else r.j

theorem col_val (l : x.val < front.length) :
    (r.rightCol x).val = old c.val front.length x.val := by rw [rightCol,dif_pos l]

theorem mapped_cut : r.rightCol c = r.j := by
  apply Fin.ext
  rw [r.col_val r.cut_lt,old_cut r.cut_lt,r.boundary]

theorem right_mono (lt : x < y) (l : y.val < front.length) : r.rightCol x < r.rightCol y := by
  change (r.rightCol x).val < (r.rightCol y).val
  rw [r.col_val (lt_trans lt l),r.col_val l]
  exact old_strict _ _ lt

def Site (x : Fin (F).width) (a : Row) (z : (G).Node) : Prop :=
  ∃ u : (H).Node, u.1.val = x.val ∧ Real u ∧ (H).height u = a ∧ r.block.Maps u z

theorem site (l : x.val < front.length) (o : Occurs F x a) : ∃ z, r.Site x a z := by
  obtain ⟨u,c,g,e⟩ := r.sharedRed.occurs l o
  obtain ⟨z,t⟩ := r.block.total g (c.trans_lt l)
  exact ⟨z,u,c,g,e,t⟩

open Classical in
noncomputable def rightRow (x : Fin (F).width) (a : Row) : Row :=
  if h : ∃ z, r.Site x a z then (G).height h.choose else a

theorem site_read {u : (H).Node} {z : (G).Node} (t : r.block.Maps u z)
    (g : Real u) (c' : u.1.val = x.val) (e : (H).height u = a) :
    z.1 = r.rightCol x ∧ (G).height z = r.rightRow x a := by
  have h : ∃ z, r.Site x a z := ⟨z,u,c',g,e,t⟩
  obtain ⟨v,cv,_,ev,b⟩ := h.choose_spec
  have id := node_eq_of_column_height (build_normal_of_success r.prep.reduced_build).toOrdered
    (show u.1 = v.1 from Fin.ext (c'.trans cv.symm)) (e.trans ev.symm)
  subst v
  constructor
  · apply Fin.ext
    rw [t.address,r.cut_column,c',r.col_val (c'.symm.trans_lt t.valid)]
  · rw [rightRow,dif_pos h,t.unique b]

theorem fixed (lt : x < c) (o : Occurs F x a) : r.rightRow x a = a := by
  obtain ⟨u,cu,g,e⟩ := r.sharedRed.occurs (lt_trans lt r.cut_lt) o
  have low : u.1.val < r.prep.root.column := by rw [cu,r.cut_column]; exact lt
  have read := r.site_read (.fixed low (r.block.preserved.mapNode_ref u)) g cu e
  exact read.2.symm.trans ((r.block.preserved.mapNode_height u).trans e)

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.site_read

