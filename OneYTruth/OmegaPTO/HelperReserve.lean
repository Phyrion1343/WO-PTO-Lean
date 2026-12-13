import OneYTruth.OmegaPTO.HelperRail
import OneYTruth.OmegaPTO.RowTracks

/-! Two successive bottom paths suffice to start a reserve.
The column just after the sentinel need not be a semantic role. -/
namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr GeneratedExpr)

abbrev secondRow := Row.bump floorRow 0
variable {A B : Mountain} {front : List Nat} {last k : Nat}
  {x y z : Fin (Frame.ofMountain A).width} {s : Expr}

theorem lowered_path (ha : build (front ++ [last]) = .ok A)
    (hb : build (front ++ [last-1]) = .ok B)
    (cy : y.val = front.length) (p : Path (Frame.ofMountain A) floorRow x y)
    (slack : (Frame.ofMountain A).value (bottom (build_normal_of_success ha) x) + 1 < last) :
    Ground (Frame.ofMountain B) x.val front.length := by
  let n := build_normal_of_success ha
  let m := build_normal_of_success hb
  have sh : Shared A B front.length := fun _ h => build_changed_last_preserves_prefix ha hb h
  obtain ⟨j,hj⟩ := last_col hb
  have xj : x.val < j.val := (show x.val < y.val from p.lt n.toOrdered).trans_eq (cy.trans hj.symm)
  obtain ⟨v,hv,vv⟩ := prior_value sh n m (x:=x) (xj.trans_eq hj)
  obtain ⟨q,hq,hit⟩ := (p.bottom_segment n).hit
  have th : Probe (Frame.ofMountain A) (bottom n y)
      ((Frame.ofMountain B).value (bottom m v)+1) (bottom n x) := by
    rw [vv]; exact ⟨_,hq,hit⟩
  obtain ⟨r,tr,probe⟩ := probe_shape n.toOrdered m.toOrdered
    (j:=bottom m j) (a:=bottom n y) (fun _ l => sh _ (l.trans_eq cy))
    (cy.trans hj.symm).le ((bottom_height _ _).trans (bottom_height _ _).symm)
    (by rw [bottom_shape ha,bottom_shape hb,cy,hj]) th
  obtain ⟨a,ja,tc⟩ := probe
  have le : (Frame.ofMountain B).value (bottom m v)+1 ≤
      (Frame.ofMountain B).value (bottom m j) := by
    rw [final_bottom hb m hj,vv]; exact Nat.le_sub_one_of_lt slack
  obtain ⟨u,h,tail⟩ := tc.loosen le
  have edge := (P_iff m.toOrdered).mpr (show Probe _ (bottom m j) _ u from ⟨_,ja,h⟩)
  have path := ParentPath.cons edge (tail.parentPath m.toOrdered h.result.1)
  refine ⟨_,_,tr.column,hj,from_parent m path ?_⟩
  exact tr.column.trans_lt xj

structure Reserve (F : Frame) (t : Fin F.width) (N : Nat) where
  atCol : Fin N → Fin F.width
  after : ∀ i, Path F floorRow t (atCol i)
  line : ∀ {i j}, i < j → Path F floorRow (atCol i) (atCol j)

theorem reserve_of_chain {F : Frame} (N : Nat) {t : Fin F.width} (b : Nat → Nat)
    (first : Ground F t.val (b 0))
    (advance : ∀ i, i+1 < N → Ground F (b i) (b (i+1))) :
    Nonempty (Reserve F t N) := by
  have all (i : Nat) (l : i < N) : Ground F t.val (b i) := by
    induction i with
    | zero => exact first
    | succ i ih => exact (ih (by omega)).trans (advance _ l)
  have chosen (i : Fin N) : ∃ z : Fin F.width, z.val = b i.val ∧ Path F floorRow t z := by
    obtain ⟨x,z,e,f,p⟩ := all i i.isLt
    exact ⟨z,f,Fin.ext e ▸ p⟩
  choose v hv pv using chosen
  refine ⟨⟨v,pv,?_⟩⟩
  intro i j ij
  have chain (a : Nat) (ai : i.val < a) (an : a < N) : Ground F (b i.val) (b a) := by
    induction a,ai using Nat.le_induction with
    | base => exact advance _ an
    | succ a _ ih => exact (ih (by omega)).trans (advance _ an)
  obtain ⟨x,y,h,k,p⟩ := chain _ ij j.isLt
  rw [← (Fin.ext (h.trans (hv i).symm) : x = v i),← (Fin.ext (k.trans (hv j).symm) : y = v j)]
  exact p

end OmegaY.PTO.Helpers
#print axioms OmegaY.PTO.Helpers.lowered_path

