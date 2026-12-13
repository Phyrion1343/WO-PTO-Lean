import OneYTruth.PairPTO.IndexSemantics
import OneYTruth.ACA.GeoTransfer

/-!
# Binary relation symbols and their program indices

A relation holds precisely when its program on the paired arguments
halts with output one. This convention includes arbitrary semidecision
procedures as well as total bit-valued order tests. The language has
no special names for transfinite induction or for 1-Y.
-/
namespace OneY.PairPTO.ACA
open Nat.Partrec (Code)
open Encodable Denumerable

def indexOf (c : Code) : Nat := encode c

theorem indexOf_pr : Primrec indexOf := Primrec.encode

def standard (i : Nat) : Nat → Nat → Prop := ProgramLt (ofNat Code i)

theorem standard_index (c : Code) : standard (indexOf c) = ProgramLt c := by
  simp [standard,indexOf]

theorem standard_names (r : Nat → Nat → Prop)
    (re : REPred (fun z : Nat × Nat => r z.1 z.2)) : ∃ i, standard i = r := by
  unfold REPred at re
  have f := (re.comp Computable.unpair).map (Computable.const (1 : Nat)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp f)
  refine ⟨indexOf c, ?_⟩
  rw [standard_index]
  funext x y
  apply propext
  change (∃ k, 1 ∈ Code.evaln k c (Nat.pair x y)) ↔ _
  rw [← Code.evaln_complete, hc]
  simp [Part.mem_map_iff,Part.mem_assert_iff]

/-- The whole vocabulary has a primitive recursive bounded test. -/
theorem standard_test :
    PrimrecPred (fun z : (Nat × Nat × Nat) × Nat =>
      Code.evaln z.2 (ofNat Code z.1.1) (Nat.pair z.1.2.1 z.1.2.2) = some 1) := by
  have i : Primrec (fun z : (Nat × Nat × Nat) × Nat => ofNat Code z.1.1) :=
    (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)
  have t : Primrec (fun z : (Nat × Nat × Nat) × Nat => Nat.pair z.1.2.1 z.1.2.2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.eq.comp (Code.primrec_evaln.comp ((Primrec.snd.pair i).pair t))
    (Primrec.const (some 1))

theorem standard_re :
    REPred (fun z : Nat × Nat × Nat => standard z.1 z.2.1 z.2.2) := by
  let T := fun z : Nat × Nat × Nat => fun k : Nat =>
    Code.evaln k (ofNat Code z.1) (Nat.pair z.2.1 z.2.2) = some 1
  have f : Partrec (fun z => Nat.rfind fun k => Part.some (decide (T z k))) :=
    Partrec.rfind standard_test.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  change _ ↔ ∃ k, T z k
  constructor
  · intro h
    obtain ⟨k,hk,_⟩ := Nat.rfind_dom.mp h
    exact ⟨k,of_decide_eq_true (Part.mem_some_iff.mp hk).symm⟩
  · rintro ⟨k,hk⟩
    exact Nat.rfind_dom.mpr ⟨k,Part.mem_some_iff.mpr (decide_eq_true hk).symm,fun _ => trivial⟩

namespace NatOrder
private def pred : Code := .comp (.prec .zero (.comp .left .right)) (.pair .zero .id)
private def sub : Code := .prec .id (.comp pred (.comp .right .right))
private def sign : Code := .prec .zero (.const 1)

/-- Swap x and y, subtract x from y, and test for a nonzero result. -/
def program : Code :=
  .comp sign (.pair .zero (.comp sub (.pair .right .left)))

private theorem comp_eval {a b : Code} {x y : Nat} (h : b.eval x = Part.some y) :
    (Code.comp a b).eval x = a.eval y := by
  change (b.eval x).bind (fun i => a.eval i) = a.eval y
  rw [h,Part.bind_some]

private theorem pair_eval {a b : Code} {x y z : Nat}
    (h : a.eval x = Part.some y) (e : b.eval x = Part.some z) :
    (Code.pair a b).eval x = Part.some (Nat.pair y z) := by
  simp only [Code.eval,h,e,Seq.seq]
  change (Part.map Nat.pair (Part.some y)).bind
    (fun f => Part.map f (Part.some z)) = _
  rw [Part.map_some,Part.bind_some,Part.map_some]

private theorem left (a b : Nat) : Code.left.eval (Nat.pair a b) = Part.some a := by
  change Part.some (Nat.pair a b).unpair.1 = _
  rw [Nat.unpair_pair]

private theorem right (a b : Nat) : Code.right.eval (Nat.pair a b) = Part.some b := by
  change Part.some (Nat.pair a b).unpair.2 = _
  rw [Nat.unpair_pair]

private theorem pred_rec (k : Nat) :
    (Code.prec .zero (.comp .left .right)).eval (Nat.pair 0 k) = Part.some (Nat.pred k) := by
  induction k with
  | zero => rw [Code.eval_prec_zero]; rfl
  | succ k ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,
      comp_eval (right _ _), left]
    rfl

private theorem pred_eval (k : Nat) : pred.eval k = Part.some (Nat.pred k) := by
  have z : Code.zero.eval k = Part.some 0 := rfl
  rw [pred,comp_eval (pair_eval z (Code.eval_id k)),pred_rec]

private theorem sub_eval (x y : Nat) : sub.eval (Nat.pair x y) = Part.some (x-y) := by
  unfold sub
  induction y with
  | zero => rw [Code.eval_prec_zero,Code.eval_id,Nat.sub_zero]
  | succ y ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,
      comp_eval (show (Code.comp .right .right).eval (Nat.pair x (Nat.pair y (x-y))) =
        Part.some (x-y) from (comp_eval (right _ _)).trans (right _ _)),pred_eval]
    congr 1

private theorem sign_eval (k : Nat) :
    sign.eval (Nat.pair 0 k) = Part.some (if 0 < k then 1 else 0) := by
  unfold sign
  induction k with
  | zero => rw [Code.eval_prec_zero]; rfl
  | succ k ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,Code.eval_const]
    simp

theorem computes (x y : Nat) :
    program.eval (Nat.pair x y) = Part.some (if x < y then 1 else 0) := by
  have flip := pair_eval (right x y) (left x y)
  have sub' := (comp_eval (a := sub) flip).trans (sub_eval y x)
  have z : Code.zero.eval (Nat.pair x y) = Part.some 0 := rfl
  rw [program,comp_eval (pair_eval z sub'),sign_eval]
  simp only [Nat.sub_pos_iff_lt]

end NatOrder

def lessIndex : Nat := indexOf NatOrder.program

theorem standard_less : standard lessIndex = (fun x y => x < y) := by
  rw [lessIndex,standard_index]
  funext x y
  apply propext
  change (∃ k, 1 ∈ Code.evaln k NatOrder.program (Nat.pair x y)) ↔ _
  rw [← Code.evaln_complete,NatOrder.computes,Part.mem_some_iff]
  by_cases h : x < y <;> simp [h]

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.standard_names
#print axioms OneY.PairPTO.ACA.standard_re
#print axioms OneY.PairPTO.ACA.standard_index
#print axioms OneY.PairPTO.ACA.standard_less

