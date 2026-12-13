import OneYTruth.OmegaPTO.RowReach

/-! The cut at a designated interior node is realized by a strict path
of actual expansions. The bad root is identified by its full executable
address, not just by a column index. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr Desc next)

variable {front : List Nat} {last N : Nat} {s : Expr} {A : Mountain} {β : Row}
local notation "F" => Frame.ofMountain A
variable {x y c : Fin (Frame.ofMountain A).width} {p u : (Frame.ofMountain A).Node}

theorem last_col {B : Mountain} (h : build (front ++ [last]) = .ok B) :
    ∃ j : Fin (Frame.ofMountain B).width, j.val = front.length := by
  refine ⟨⟨front.length,?_⟩,rfl⟩
  change front.length < B.size
  rw [build_size h]
  simp

theorem target_size (ha : build (front ++ [last]) = .ok A)
    (n : (F).Normal) (ey : y.val = front.length)
    (c : u.1 = x) (h : Segment F β p u) (b : Path F (Row.bump 1 0) x y) :
    let v := (F).value (bottom n x)
    let k := v - (F).value u + (F).value p + 1
    1 < k ∧ k ≤ v ∧ v < last ∧
      (F).value u = (v-k) + (F).value p + 1 := by
  have l := value_bottom_le n h.child.real
  rw [c] at l
  have d := (b.bottom_segment n).smaller
  rw [final_bottom ha n ey] at d
  have e := h.smaller
  have r := n.real_positive p h.parent.real
  dsimp only
  omega

theorem preparation_lands (ha : build (front ++ [last]) = .ok A)
    (n : (F).Normal) (ey : y.val = front.length)
    (cu : u.1 = x) (h : Segment F β p u) (b : Path F (Row.bump 1 0) x y)
    (prep : Preparation front N)
    (l : N ≤ (F).value (bottom n x))
    (e : (F).value u = ((F).value (bottom n x) - N) + (F).value p + 1) :
    prep.root = ref p ∧ prep.rootCell = (F).cell p ∧ prep.lastTop.row = β ∧
      prep.lastTop.value = 1 := by
  let m := build_normal_of_success prep.initial_build
  obtain ⟨j,cj⟩ := last_col prep.initial_build
  have sh : Shared A prep.initial j.val :=
    fun i hi => build_changed_last_preserves_prefix ha prep.initial_build (hi.trans_eq cj)
  have val := final_bottom prep.initial_build m cj
  have sync := lower_of_path (n := n) (m := m) (d := (F).value (bottom n x) - N)
    ha prep.initial_build sh (ey.trans cj.symm) b (by omega)
  obtain ⟨z,w,t,cz,_,_,tw,_,zt,row,v,none,left⟩ := sync.land cu h e
  have a := top_eq prep ((congrArg Fin.val ((upper_spec zt).1.trans cz)).trans cj) none
  have r : prep.root = ref p := Option.some.inj
    (prep.top_left.symm.trans ((congrArg Cell.left a).trans left))
  have cell := prep.initial_root
  rw [r,← tw.addr,cellAt_of_frame_node] at cell
  exact ⟨r,(Except.ok.inj cell).symm.trans tw.cell,(congrArg Cell.row a).trans row,
    (congrArg Cell.value a).trans v⟩

theorem internal_landing (ha : build (front ++ [last]) = .ok A)
    (ey : y.val = front.length) (h : Path F β c x) (b : Path F (Row.bump 1 0) x y)
    (es : s.val = front ++ [last]) :
    let n := build_normal_of_success ha
    ∃ (p u : (F).Node) (N : Nat) (t : Expr) (prep : Preparation front N),
      p.1 = c ∧ u.1 = x ∧ Segment F β p u ∧
      N = (F).value (bottom n x) - (F).value u + (F).value p + 1 ∧
      1 < N ∧ N ≤ (F).value (bottom n x) ∧ (F).value (bottom n x) < last ∧
      t.val = front ++ [N] ∧ Desc t s ∧
      prep.root = ref p ∧ prep.rootCell = (F).cell p ∧ prep.lastTop.row = β ∧
        prep.lastTop.value = 1 := by
  let n := build_normal_of_success ha
  obtain ⟨p,u,cp,cu,g⟩ := h.segment n
  let k := (F).value (bottom n x) - (F).value u + (F).value p + 1
  obtain ⟨pos,l,d,e⟩ := target_size ha n ey cu g b
  obtain ⟨t,v,ts⟩ := lower_to es (N := k) (Nat.zero_lt_of_lt pos) (l.trans_lt d)
  obtain ⟨prep⟩ := prepare_word (v ▸ t.property) pos
  exact ⟨p,u,k,t,prep,cp,cu,g,rfl,pos,l,d,v,ts,preparation_lands ha n ey cu g b prep l e⟩

end OmegaY.PTO

#print axioms OmegaY.PTO.internal_landing

