import OneYTruth.BareGap.Readable
import OneYTruth.Gap.ScheduleRead
import OneYTruth.Gap.SetTreeNames

/-! Finite initial segments of the schedule. Outside the chosen blocks no row contributes any entries. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
namespace Blocks
variable {B : Base} {n : ℕ} {s t u v : Sym 0 B} {i j : Ix 0 B} {R : History 0 B}
noncomputable section

def inside (n : ℕ) (i : Ix 0 B) := cast B.H (ofLex i).1 < cast B.H (digit B n)
def valid (n : ℕ) (i : Ix 0 B) := ∃ j : Fin (n+1), (ofLex i).1 = digit B (j.val+1)

theorem downward (l : i ≤ j) (a : inside n j) : inside n i := by
  letI := numOrder B.H
  apply lt_of_le_of_lt _ a
  rcases l.lt_or_eq with u|rfl
  · rcases Prod.Lex.lt_iff.mp u with q|⟨q,_⟩
    · exact le_of_lt q
    exact le_of_eq (congrArg (cast B.H) q)
  exact le_rfl

theorem first_iff (i : Ix 0 B) : (ofLex i).1 = zNum B.H ↔ ∃ x, i = baseDigit B.H 0 x := by
  refine ⟨fun a => ⟨last B.H i,?_⟩,fun ⟨x,h⟩ => h ▸ rfl⟩
  apply ofLex.injective
  refine Prod.ext a (ofLex.injective ?_)
  funext j
  fin_cases j
  rfl

theorem exact_digit {a : Num B.V} (l : cast B.H a < cast B.H (digit B n)) :
    ∃ k < n, a = digit B k := by
  induction n with
  | zero => exact ((num_zero B.H a).not_gt l).elim
  | succ n ih =>
    rw [digit,bump_cast,lt_next_iff] at l
    rcases l.lt_or_eq with h|h
    · obtain ⟨k,m,r⟩ := ih h
      exact ⟨k,Nat.lt_succ_of_lt m,r⟩
    exact ⟨n,Nat.lt_succ_self _,pos_inj (H:=B.H) (congrArg (obj B.H) h)⟩

theorem covered (v : inside (n+2) i) : (∃ x, i = baseDigit B.H 0 x) ∨ valid n i := by
  obtain ⟨k,l,u⟩ := exact_digit v
  cases k with
  | zero => exact .inl ((first_iff i).mp u)
  | succ k => exact .inr ⟨⟨k,by omega⟩,u⟩

theorem later (a : valid n i) : Late B.H i := by
  letI := numOrder B.H
  obtain ⟨j,l⟩ := a
  intro q
  have w : digit B 0 = digit B (j.val+1) := ((first_iff i).mpr q).symm.trans l
  exact (Nat.succ_ne_zero _) ((Aux.Joint.Packed.digits_strict B).injective w).symm

theorem valid_inside (a : valid n i) : inside (n+2) i := by
  obtain ⟨j,l⟩ := a
  unfold inside
  rw [l]
  exact Aux.Joint.Packed.digits_strict B (show j.val+1 < n+2 by omega)

theorem old_inside (n : ℕ) (x : O B.H) : inside (n+1) (baseDigit B.H 0 x) :=
  Aux.Joint.Packed.digits_strict B (Nat.succ_pos n)

structure Solution (n : ℕ) (R : History 0 B) : Prop where
  read : ReadsPhase B.H (X:=Unit) ∅ (fun _ => R)
  old : ∀ p z, lead p = zNum B.H → (R p z ↔ early B p z (fun _ _ => False))
  rows : letI := numOrder B.H
         ∀ p z, valid n (ofLex p).1 → (R p z ↔ process 0 B p z (prev R p))
  off : ∀ p z, R p z → inside (n+2) (ofLex p).1

namespace Solution
variable (h : Solution n R)
include h

theorem initial_row (i : O B.H) (x : Obj B) (s : Sym 0 B) :
    child R s (baseDigit B.H 0 i,x) ↔ ∃ j, j < i ∧ s.1 = baseDigit B.H 0 j ∧
      Mem (part B.V) (EarlyOut B.H j s.2) (EarlyOut B.H i x) := by
  unfold child
  rw [h.old _ _ rfl]
  change (zNum B.H = zNum B.H ∧ (one B = one B ∧ oldChild _ _ ∨ one B = two B ∧ _)) ↔ _
  simp only [one_ne_two,true_and,false_and,or_false,oldChild,childKey_eq,and_assoc]
  constructor
  · rintro ⟨_,_,rfl,rfl,j,e,r⟩
    obtain rfl := (base_lt B.H 0).injective e
    exact r
  exact fun a => ⟨_,_,rfl,rfl,i,rfl,a⟩

theorem old_same (i j : O B.H) (x y : Obj B) :
    same R (baseDigit B.H 0 i,x) (baseDigit B.H 0 j,y) ↔
      EarlyOut B.H i x = EarlyOut B.H j y := by
  have v := max_choice (baseDigit B.H 0 i) (baseDigit B.H 0 j)
  have l : (ofLex (max (baseDigit B.H 0 i) (baseDigit B.H 0 j))).1 = zNum B.H :=
    v.elim (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  unfold same
  rw [h.old (time (max (baseDigit B.H 0 i) (baseDigit B.H 0 j)) (two B) (zNum B.H)) _ l]
  unfold early
  simp only [l,lead,time,ofLex_toLex,(one_ne_two B).symm,true_and,false_and,false_or,
    oldSame,eqKey_eq,and_assoc]
  constructor
  · rintro ⟨_,_,rfl,rfl,k,e,m,f,t⟩
    obtain rfl := (base_lt B.H 0).injective e
    obtain rfl := (base_lt B.H 0).injective f
    exact t
  exact fun a => ⟨_,_,rfl,rfl,i,rfl,j,rfl,a⟩

end Solution

#print axioms Solution.old_same
end
end Blocks
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
