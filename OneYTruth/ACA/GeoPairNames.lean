import OneYTruth.ACA.GeoPairClause
import OneYTruth.ACA.Enumeration
import OneYTruth.PairPTO.Calibration

/-! The programs naming the witnesses and the arithmetic parameters
of the reflection-pair sentence. The edge relation is only required to
be recursively enumerable. -/
namespace OneY.PairPTO.ACA
namespace PairClause
open Transfer

private theorem unary_name (f : Nat → Nat) (a : Primrec f) :
    ∃ i, standard i = fun x y => f x = y :=
  standard_names _ (Primrec.eq.comp (a.comp Primrec.fst) Primrec.snd).computablePred.to_re

noncomputable def leftIndex : Nat :=
  (unary_name _ (Primrec.fst.comp Primrec.unpair)).choose

noncomputable def rightIndex : Nat :=
  (unary_name _ (Primrec.snd.comp Primrec.unpair)).choose

noncomputable def fetchIndex : Nat :=
  (unary_name _ fetch_pr).choose

theorem standard_left : standard leftIndex = fun x y => x.unpair.1 = y :=
  (unary_name _ (Primrec.fst.comp Primrec.unpair)).choose_spec

theorem standard_right : standard rightIndex = fun x y => x.unpair.2 = y :=
  (unary_name _ (Primrec.snd.comp Primrec.unpair)).choose_spec

theorem standard_fetch : standard fetchIndex = fun x y => fetch x = y :=
  (unary_name _ fetch_pr).choose_spec

private theorem layer_name (r : Nat) :
    ∃ i, standard i = fun x _ => x < r :=
  standard_names _ (Primrec.nat_lt.comp Primrec.fst (Primrec.const r)).computablePred.to_re

noncomputable def layerIndex (r : Nat) : Nat := (layer_name r).choose

theorem standard_layer (r : Nat) : standard (layerIndex r) = fun x _ => x < r :=
  (layer_name r).choose_spec

def atom (r a b : Nat) := Sparse.Code.rel r a.unpair.1 a.unpair.2 b.unpair.1 b.unpair.2

open scoped Classical in
theorem atom_re (r : Nat) : REPred (fun z : Nat × Nat => atom r z.1 z.2) := by
  let test := fun z : Nat × Nat => fun i : Nat =>
    Sparse.Code.edgeBy r z.1.unpair.1 z.1.unpair.2 z.2.unpair.1 z.2.unpair.2 i = true
  have a : Primrec (fun z : (Nat × Nat) × Nat => z.1.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)
  have b : Primrec (fun z : (Nat × Nat) × Nat => z.1.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
  have check : PrimrecPred (fun z : (Nat × Nat) × Nat => test z.1 z.2) :=
    Primrec.eq.comp (Sparse.Code.uniform_edgeBy_comp (Primrec.const r)
      (Primrec.fst.comp a) (Primrec.snd.comp a) (Primrec.fst.comp b) (Primrec.snd.comp b)
      Primrec.snd) (Primrec.const true)
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (test z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  change _ ↔ ∃ i, test z i
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

noncomputable def atomIndex (r : Nat) : Nat := (standard_names (atom r) (atom_re r)).choose

theorem standard_atom (r : Nat) : standard (atomIndex r) = atom r :=
  (standard_names _ (atom_re r)).choose_spec

noncomputable def symbols (r lt atom : Nat) : Nat → Nat
  | 0 => lt
  | 1 => atom
  | 2 => lessIndex
  | 3 => leftIndex
  | 4 => rightIndex
  | 5 => fetchIndex
  | 6 => layerIndex r
  | _ => lt

end PairClause

open PairClause

theorem Transfer.graph_set {N : Type} {W : Nat → N → N → Prop} {P : N → Prop}
    (h : Transfer standard W P) [Nonempty N] (i : Nat) :
    ∃ L : N → Prop, Definable W P L ∧ ∀ x y,
      (∃ z, W leftIndex z x ∧ W rightIndex z y ∧ L z) ↔ W i x y := by
  obtain ⟨G⟩ := h.pairing standard_left standard_right
  have dl := Definable₂.rel W P leftIndex
  have dr := Definable₂.rel W P rightIndex
  rw [G.L] at dl
  rw [G.R] at dr
  refine ⟨_,(Definable₂.rel W P i).pre dl dr,fun x y => ?_⟩
  simp only [← and_assoc,← G.graph]
  simp [G.fst,G.snd]

end OneY.PairPTO.ACA
