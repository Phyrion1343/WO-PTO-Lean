import OneYTruth.Gap.RowRecOrder

/-! One internal layer coordinate and one price coordinate in a one-dimensional packet. -/
namespace OmegaY.PTO.Gap.Thin.GOne
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}

abbrev Idx (H : HeadData V) := RowRec.Index H 2 1

def Good (n : Num V) (s : Idx H) :=
  s.digits 0 ≤ number H n ∧ (s.digits 1 < s.target ∨ s.digits 1 = a H)

theorem good_small (n : Num V) : RowRec.Small H (@Good U V H n) := by
  intro X Γ s t
  exact ((Eval.axis_lt (Eval.constAxis (number H n)) (t.digits 0)).neg.congr
    (fun _ => not_lt)).and ((Eval.axis_lt (t.digits 1) t.target).or
    (Eval.axis_eq (t.digits 1) (Eval.constAxis (a H))))

end OmegaY.PTO.Gap.Thin.GOne
