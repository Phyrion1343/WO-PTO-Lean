import OneYTruth.Gap.AuxGround
import OneYTruth.WeakTR.Base

/-! The two-sorted part has full comprehension. Its dummy third sort is a singleton. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {N R C : Type} (B : Structure N R C)

abbrev EmptyForm := F 0 0 0
def reduct : Frame 0 0 0 N R Unit where
  eqN := B.eqN
  mem := B.mem
  test := B.test
  eqO _ _ := True
  lt _ _ := False
  rel j := Fin.elim0 j

def eraseAtom : Atom 0 0 0 → Form
  | .bot | .below .. | .past .. => .bot
  | .numEq i j => equ i j
  | .test t i j => tst t i j
  | .mem i X => bit i X
  | .legal .. | .same .. => F.bot.neg
  | .call j _ _ => Fin.elim0 j

def erase : EmptyForm → Form
  | .atom a => eraseAtom a
  | .imp p q => (erase p).imp (erase q)
  | .all .num i p => .all .num i (erase p)
  | .all .set X p => .all .set X (erase p)
  | .all .ord _ p => erase p

theorem low_erase (p : EmptyForm) : Low (erase p) := by
  induction p with
  | atom a =>
    cases a with
    | numEq i j => exact .equ i j
    | test t i j => exact .tst t i j
    | mem i X => exact .bit i X
    | legal | same => exact Low.bot.neg
    | call j => exact Fin.elim0 j
    | _ => exact .bot
  | imp _ _ a b => exact a.imp b
  | all s i _ h =>
    cases s with
    | num => exact .num i h
    | set => exact .real i h
    | ord => exact h

theorem read_erase (p : EmptyForm) (v : Val N R Unit) (c : ℕ → C) :
    B.holds ⟨v.num,v.real,c⟩ (erase p) ↔ (reduct B).holds v p := by
  induction p generalizing v with
  | atom a =>
    cases a with
    | legal u =>
      exact iff_of_true (fun x => x) (fun _ _ _ => .inr trivial)
    | past u t =>
      exact iff_of_false id (fun ⟨_,_,_,f⟩ => f)
    | same => exact iff_of_true (fun x => x) trivial
    | call j => exact Fin.elim0 j
    | _ => rfl
  | imp _ _ l r => exact imp_congr (l v) (r v)
  | all s i _ ih =>
    cases s with
    | num => exact forall_congr' fun x => ih {v with num := update v.num i x}
    | set => exact forall_congr' fun x => ih {v with real := update v.real i x}
    | ord =>
      rw [erase,ih,Frame.holds]
      have e (x : Unit) : update v.ord i x = v.ord := Subsingleton.elim _ _
      simp only [e,forall_const]

theorem Model.plain [Nonempty C] {c : Bool} (s : Model c B) : Plain (reduct B) := by
  refine ⟨s.eq,fun v i _ p _ => ?_⟩
  let u : Val N R C := ⟨v.num,v.real,fun _ => Classical.arbitrary C⟩
  obtain ⟨X,h⟩ := s.comp u i (low_erase p)
  refine ⟨X,funext fun n => ?_⟩
  exact (congrFun h n).trans (propext (read_erase B p {v with num := update v.num i n} u.ord))

#print axioms Model.plain

end OneY.WeakTR.Source
