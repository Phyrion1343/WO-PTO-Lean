import OneYTruth.OmegaPTO.HelperReserve
import OmegaY.Expansion.DynamicsRowBound

namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (GeneratedExpr)

theorem trim {s : GeneratedExpr} {A : Mountain} (ha : build s.val.val = .ok A)
    (j : Fin (Frame.ofMountain A).width) :
    ∃ (s' : GeneratedExpr) (B : Mountain) (front : List Nat) (last : Nat),
      Dynamics.Path s.val s'.val ∧ s'.val.val = front ++ [last] ∧
      build (front ++ [last]) = .ok B ∧ Shared A B (j.val+1) ∧ front.length = j.val := by
  let v := Dynamics.take s.val (j.val+1)
  have e : j.val < s.val.val.length := (show j.val < A.size from j.isLt).trans_eq (build_size ha)
  have val : v.val = s.val.val.take j.val ++ [s.val.val[j.val]] :=
    List.take_succ_eq_append_getElem e
  have d := Dynamics.diagram_build v
  refine ⟨⟨v,s.property.take _⟩,Dynamics.diagram v,_,_,Dynamics.path_take _ _,val,
    val ▸ d,?_,by simp [List.length_take,Nat.min_eq_left e.le]⟩
  have first : build (s.val.val.take (j.val+1) ++ s.val.val.drop (j.val+1)) = .ok A := by
    simpa using ha
  have second : build (s.val.val.take (j.val+1) ++ []) = .ok (Dynamics.diagram v) := by
    rw [List.append_nil]; exact d
  intro i l
  exact build_common_prefix first second (by simpa [List.length_take,Nat.min_eq_left (show j.val+1 ≤ s.val.val.length from e)] using l)

end OmegaY.PTO.Helpers
