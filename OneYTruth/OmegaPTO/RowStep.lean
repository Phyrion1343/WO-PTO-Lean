import OneYTruth.OmegaPTO.RowFloor

/-!
# Native internal cut and one-copy boundary

This is the packaged form of the first three sections of the native
construction. Every intermediate word and every mountain in the result
is tied to the executable expansion or builder. The output retains all
old columns before the last input column. For paths ending at the new
boundary, the ancestors are still the literal left-hand copies.
-/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr Desc next)

variable {front : List Nat} {last : Nat} {s : Expr} {A : Mountain}
  {β : Row} {x y c : Fin (Frame.ofMountain A).width}

structure RowStep (s : Expr) (ha : build (front ++ [last]) = .ok A)
    (β : Row) (c x : Fin (Frame.ofMountain A).width) where
  p : (Frame.ofMountain A).Node
  u : (Frame.ofMountain A).Node
  p_col : p.1 = c
  u_col : u.1 = x
  segment : Segment (Frame.ofMountain A) β p u
  N : Nat
  target : N = (Frame.ofMountain A).value (bottom (build_normal_of_success ha) x) -
    (Frame.ofMountain A).value u + (Frame.ofMountain A).value p + 1
  nontrivial : 1 < N
  smaller : N < last
  t : Expr
  values : t.val = front ++ [N]
  strict : Desc t s
  generated : Dynamics.Generated t
  prep : Preparation front N
  root : prep.root = ref p
  rootCell : prep.rootCell = (Frame.ofMountain A).cell p
  cut : prep.lastTop.row = β
  top : prep.lastTop.value = 1
  copied : Desc (next t 1) s
  standard : Dynamics.Generated (next t 1)
  B : Mountain
  run : build (next t 1).val = .ok B
  j : Fin (Frame.ofMountain B).width
  boundary : j.val = front.length
  width : B.size = front.length + (front.length - c.val)
  shared : Shared A B j.val
  lower : ∀ α a, α < β → Path (Frame.ofMountain A) α a x →
    ∃ b : Fin (Frame.ofMountain B).width, b.val = a.val ∧ Path (Frame.ofMountain B) α b j
  atRoot : ∀ α a, Path (Frame.ofMountain A) α a c →
    ∃ b : Fin (Frame.ofMountain B).width, b.val = a.val ∧ Path (Frame.ofMountain B) α b j
  below : ∃ z : (Frame.ofMountain B).Node, z.1 = j ∧ z.2.val = u.2.val ∧
    (Frame.ofMountain B).height z = (Frame.ofMountain A).height u ∧
    (Frame.ofMountain B).value z = (Frame.ofMountain A).value p ∧ Below (Frame.ofMountain B) β z
  upper : ∀ v : (Frame.ofMountain A).Node, v.1 = c →
    (Frame.ofMountain A).height p < (Frame.ofMountain A).height v →
    ∃ w : (Frame.ofMountain B).Node, w.1 = j ∧ Real w ∧
      (Frame.ofMountain B).cell w = (Frame.ofMountain A).cell v

theorem row_step (g : Dynamics.Generated s) (es : s.val = front ++ [last])
    (ha : build (front ++ [last]) = .ok A) (ey : y.val = front.length)
    (h : Path (Frame.ofMountain A) β c x)
    (b : Path (Frame.ofMountain A) (Row.bump 1 0) x y) :
    Nonempty (RowStep s ha β c x) := by
  obtain ⟨p,u,k,t,prep,B,hb,j,cp,cu,seg,target,pos,l,d,eq,ts,tg,
    root,cell,row,one,copy,standard,hj,low,val,paths⟩ := copy_landing g es ha ey h b
  obtain ⟨z,cz,iz,rz,vz,bz,_⟩ := low.graft cu seg val
  have length : B.size = front.length + (front.length - c.val) := by
    have run := Dynamics.next_run t 1
    rw [eq] at run
    have len := prep.expand_length pos (by decide) run
    have col : prep.root.column = c.val := (congrArg Ref.column root).trans (congrArg Fin.val cp)
    rw [build_size hb,len,col,one_mul]
  refine ⟨⟨p,u,cp,cu,seg,k,target,pos,l.trans_lt d,t,eq,ts,tg,
    prep,root,cell,row,one,copy,standard,B,hb,j,hj,length,low.shared,paths,?_,
    ⟨z,cz,iz,rz.row,vz,bz⟩,?_⟩⟩
  · exact fun _ _ path => low.root_path cu seg val (cp.symm ▸ h) (cp.symm ▸ path)
  · exact fun _ c' lt => low.upper_suffix cu seg val (c'.trans cp.symm) lt

theorem RowStep.frozen {ha : build (front ++ [last]) = .ok A} (r : RowStep s ha β c x)
    {α : Row} {a b : Fin (Frame.ofMountain A).width} (h : Path (Frame.ofMountain A) α a b)
    (l : b.val < front.length) :
    ∃ v w : Fin (Frame.ofMountain r.B).width,
      v.val = a.val ∧ w.val = b.val ∧ Path (Frame.ofMountain r.B) α v w :=
  r.shared.path (build_normal_of_success ha) (build_normal_of_success r.run) h
    (l.trans_eq r.boundary.symm)

end OmegaY.PTO
#print axioms OmegaY.PTO.row_step
#print axioms OmegaY.PTO.RowStep.frozen

