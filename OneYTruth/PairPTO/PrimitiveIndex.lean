import Mathlib.Computability.RE

/-! A primitive-recursive decision procedure can be presented by a program
whose syntax omits unbounded search. This property concerns the particular
program, not only the function it computes on standard inputs. -/
namespace OneY.PairPTO.Calibration
open Nat.Partrec (Code)

def NoSearch : Code → Prop
  | .zero | .succ | .left | .right => True
  | .pair f g | .comp f g | .prec f g => NoSearch f ∧ NoSearch g
  | .rfind' _ => False

theorem NoSearch.const (n : Nat) : NoSearch (Code.const n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨trivial,ih⟩

theorem NoSearch.curry {c : Code} (h : NoSearch c) (n : Nat) : NoSearch (c.curry n) :=
  ⟨h,const n,trivial,trivial⟩

theorem compile_primrec {f : Nat → Nat} (h : Nat.Primrec f) :
    ∃ c : Code, NoSearch c ∧ ∀ x, c.eval x = Part.some (f x) := by
  induction h with
  | zero => exact ⟨.zero,trivial,fun _ => rfl⟩
  | succ => exact ⟨.succ,trivial,fun _ => rfl⟩
  | left => exact ⟨.left,trivial,fun _ => rfl⟩
  | right => exact ⟨.right,trivial,fun _ => rfl⟩
  | @pair f g _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨.pair a b,⟨ha,hb⟩,fun x => ?_⟩
    simp only [Code.eval,ea,eb,Seq.seq]
    change (Part.map Nat.pair (Part.some (f x))).bind
      (fun y => Part.map y (Part.some (g x))) = _
    rw [Part.map_some,Part.bind_some,Part.map_some]
  | @comp f g _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨.comp a b,⟨ha,hb⟩,fun x => ?_⟩
    simp only [Code.eval,eb]
    change (Part.some (g x)).bind (fun y => a.eval y) = _
    rw [Part.bind_some,ea]
  | @prec f g _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨.prec a b,⟨ha,hb⟩,fun x => ?_⟩
    obtain ⟨z,n,rfl⟩ : ∃ z n, Nat.pair z n = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [Nat.unpaired,Nat.unpair_pair]
    induction n with
    | zero => rw [Code.eval_prec_zero]; exact ea _
    | succ n ih =>
      rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,eb]

open scoped Classical

theorem compile_test {P : Nat → Prop} (p : PrimrecPred P) :
    ∃ c : Code, NoSearch c ∧
      ∀ x, c.eval x = Part.some (if P x then 1 else 0) :=
  compile_primrec (Primrec.nat_iff.mp
    (Primrec.ite p (Primrec.const 1) (Primrec.const 0)))

end OneY.PairPTO.Calibration
#print axioms OneY.PairPTO.Calibration.compile_test
