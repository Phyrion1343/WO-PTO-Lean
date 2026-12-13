import OneYTruth.ACA.GeoMachineTransfer
import OneYTruth.ACA.GeoPR
import OneYTruth.ACA.Enumeration
import OneYTruth.PairPTO.GeomCalibration

/-!
# Geometric bridge in the definable part of any elementary number model

The run sentence uses only the symbols for initial tables and the
one-round relation on finite tables. The latter is semidecidable by a
finite script certificate. In particular the sentence does not refer to
the KB ordering. Number induction and transfer are supplied separately
by the generic model. This theorem by itself does not assert that every
model of PA satisfies all true arithmetic sentences.
-/
namespace OneY.PairPTO.ACA

open Geo
open Encodable
open scoped Classical

theorem Geo.Codes.step_re (s : Nat) :
    REPred (fun z : Nat × Nat => Codes.step s z.1 z.2) := by
  let test := fun z : Nat × Nat => fun i : Nat => Codes.witness s z.1 z.2 i
  have check : PrimrecPred (fun z : (Nat × Nat) × Nat => test z.1 z.2) :=
    (Codes.witness_pr s).comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (test z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  rcases z with ⟨x,y⟩
  rw [Codes.step_arith]
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    have b : Codes.witness s x y i := of_decide_eq_true (Part.mem_some_iff.mp hi).symm
    exact ⟨i,Denumerable.ofNat Scripts.Box x,Denumerable.ofNat Scripts.Box y,
      Denumerable.encode_ofNat _,Denumerable.encode_ofNat _,b⟩
  · rintro ⟨i,_,_,_,_,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

theorem initial_graph (s : Nat) :
    REPred (fun z : Nat × Nat => (Codes.machine s).start z.1 = z.2) :=
  (Primrec.eq.comp ((Codes.start_pr s).comp Primrec.fst) Primrec.snd).computablePred.to_re

noncomputable def startIndex (s : Nat) : Nat :=
  (standard_names (fun x y => (Codes.machine s).start x = y) (initial_graph s)).choose

noncomputable def roundIndex (s : Nat) : Nat :=
  (standard_names (Codes.step s) (Codes.step_re s)).choose

theorem standard_start (s : Nat) :
    standard (startIndex s) = (fun x y => (Codes.machine s).start x = y) :=
  (standard_names _ (initial_graph s)).choose_spec

theorem standard_round (s : Nat) : standard (roundIndex s) = (Codes.machine s).step :=
  (standard_names _ (Codes.step_re s)).choose_spec

/-- The number zero and the successor are those of the given model.
Only the graph of the run is quantified over the second-order part. -/
def Geometric {N : Type} [LinearOrder N] [Zero N]
    {W : Nat → N → N → Prop} {P : N → Prop} (D : DefArithmetic W P) (s : Nat) : Prop :=
  ¬ ∃ n, ∃ f : N → N, DefFn W P f ∧ W (startIndex s) n (f 0) ∧
    ∀ i, W (roundIndex s) (f i) (f (D.S i))

variable {N : Type} [LinearOrder N] [Zero N]
  {W : Nat → N → N → Prop} {P : N → Prop}

theorem Transfer.geom (h : Transfer standard W P) (D : DefArithmetic W P)
    (less : W lessIndex = (· < ·)) {s lt : Nat}
    (order : standard lt = geomComparator s) :
    Geometric D s ↔ Geo.TI D.model (W lt) := by
  obtain ⟨B,internal,eq,start,step⟩ := h.machine (Codes.machine s) D standard_less less
    order (standard_start s) (standard_round s)
    (Codes.root_pr s) (Codes.sub_pr s) (Codes.child_pr s) (Codes.digit_pr s) (Codes.table_pr s)
  rw [← eq,← internal.bridge_ti]
  unfold Geometric Terminates
  rw [start,step]
  exact not_congr (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr eq_comm Iff.rfl))

theorem Transfer.geom_indexed (h : Transfer standard W P) (D : DefArithmetic W P)
    (less : W lessIndex = (· < ·)) (n : Nat) :
    Geometric D (n+1) ↔ Geo.TI D.model (W (indexOf (Calibration.geom n).index)) := by
  apply h.geom D less
  rw [standard_index,program_eq]
  rfl

end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.Transfer.geom
#print axioms OneY.PairPTO.ACA.Transfer.geom_indexed
