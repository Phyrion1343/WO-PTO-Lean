import OneYTruth.WeakTR.ScriptMachine

/-! All finite node operations have primitive recursive graphs. The one-round relation admits a uniform enumerable index. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


theorem path_pr (m) : Primrec (path m) :=
  History.read_pr.comp (Primrec.const m) Primrec.id

theorem digit_pr (m) : Primrec (digit m) :=
  (Primrec.list_getD 0).comp (path_pr m)
    (Primrec.nat_sub.comp (Primrec.list_length.comp (path_pr m)) (Primrec.const 1))

private theorem sub_check (p q : List Nat) :
    p = List.take p.length q ↔ ∃ v, q = p ++ v := by
  constructor
  · intro h
    exact ⟨q.drop p.length,(List.take_append_drop p.length q).symm.trans
      (congrArg (fun z => z ++ q.drop p.length) h.symm)⟩
  · rintro ⟨v,rfl⟩
    simp

theorem sub_pr (m : ℕ) : PrimrecRel (Sub m) := by
  have hp := (path_pr m).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr m).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  exact (Primrec.eq.comp hp (Primrec.list_take.comp (Primrec.list_length.comp hp) hx)).of_eq
    (fun _ => sub_check _ _)

theorem child_pr (m) : PrimrecRel (Child m) := by
  have hp := (path_pr m).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr m).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  have hd := (digit_pr m).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  apply (Primrec.eq.comp hx (Primrec.list_append.comp hp
      (Primrec.list_cons.comp hd (Primrec.const [])))).of_eq
  exact fun z => ⟨fun h => ⟨_,h⟩,fun h => dig h⟩

theorem state_pr (m) : Primrec (machine m).state :=
  Primrec.encode.comp (Primrec.option_getD.comp
    (Chart.run_pr.comp (Primrec.const _) (path_pr m)) (Primrec.const []))

theorem test_pr : PrimrecPred fun z : (ℕ × ℕ) × ℕ => test z.1.1 z.1.2 z.2 := by
  have a : Primrec (fun z : (ℕ × ℕ) × ℕ => decode (α:=List ℕ) z.1.1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.fst)
  have b : Primrec (fun z : (ℕ × ℕ) × ℕ => decode (α:=List ℕ) z.1.2) :=
    Primrec.decode.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.eq.comp (Primrec.option_isSome.comp b) (Primrec.const true)).and
    (Primrec.eq.comp (Chart.advance_pr.comp a Primrec.snd) b)

open scoped Classical

theorem move_re : REPred (fun z : ℕ × ℕ => move z.1 z.2) := by
  let t := fun z : ℕ × ℕ => fun i => test z.1 z.2 i
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (t z i))) :=
    Partrec.rfind test_pr.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  rintro ⟨i,h⟩
  exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

noncomputable def moveIndex := (standard_names move move_re).choose

theorem init_re (m) :
    REPred (fun z : ℕ × ℕ => (machine m).start z.1 = z.2) :=
  (Primrec.eq.comp (Primrec.const (encode (term m).val.values)) Primrec.snd).computablePred.to_re

noncomputable def initIndex (m) := (standard_names (fun i j => (machine m).start i = j) (init_re m)).choose

theorem standard_init (m) : standard (initIndex m) = fun i j => (machine m).start i = j :=
  (standard_names (fun i j => (machine m).start i = j) (init_re m)).choose_spec

theorem standard_move : standard moveIndex = move := (standard_names _ move_re).choose_spec

#print axioms standard_move
end Script

end OneY.WeakTR
