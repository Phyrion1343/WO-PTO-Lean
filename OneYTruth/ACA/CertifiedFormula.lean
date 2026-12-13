import OneYTruth.ACA.CertificateQuantifier
import OneYTruth.ACA.Models

/-! From binary program relations to arbitrary finite first-order formulas.
Free number variables are universally closed using a single tuple code. -/
namespace OneY.PairPTO.ACA.Raw
open Function Second
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
abbrev Relations : Prop :=
  ∀ r : Nat, Certified (fun {_} _ _ {W} R e => W r (R.left e) (R.right e)) ∧
    Certified (fun {_} _ _ {W} R e => ¬ W r (R.left e) (R.right e))

def env (a : Nat → Func) (R : RawModel W) (e : N) : Nat → N :=
  fun i => a i R e

def push (a : Nat → Func) (j : Nat) : Nat → Func :=
  fun i => fun R e => if i = j then R.right e else a i R (R.left e)

theorem push_pr {a : Nat → Func} (h : ∀ i, PR (a i)) (j i : Nat) : PR (push a j i) := by
  by_cases e : i = j
  · have u : @Eq Func (push a j i) (fun R x => R.right x : Func) := by
      funext N l z W R x
      simp [push,e]
    rw [u]
    exact PR.id.right
  have u : @Eq Func (push a j i) (fun R x => a i R (R.left x) : Func) := by
    funext N l z W R x
    simp [push,e]
  rw [u]
  exact (h i).comp PR.id.left

theorem push_env (a : Nat → Func) (j : Nat) (R : RawModel W) (e t : N) :
    env (push a j) R (R.pair e t) = update (env a R e) j t := by
  funext i
  by_cases h : i = j <;> simp [env,push,h,R.left_pair,R.right_pair]

def testFormula (p : Fml) (a : Nat → Func) (R : RawModel W) (e : N) :=
  p.Real W (fun _ => False) (env a R e)

theorem formula_checks (rel : Relations) (p : Fml) (a : Nat → Func) (h : ∀ i, PR (a i)) :
    Certified (testFormula p a) ∧ Certified (fun R e => ¬testFormula p a R e) := by
  induction p generalizing a with
  | eq i j =>
    have w := (h i).eq (h j)
    exact ⟨w.certified,w.neg.certified⟩
  | pred i =>
    have w := (PR.id.eq PR.id).neg.of_iff (Q := fun _ _ => False) (fun _ _ => by simp)
    exact ⟨w.certified,w.neg.certified⟩
  | rel r i j =>
    obtain ⟨p,q⟩ := rel r
    have u := (h i).pair (h j)
    constructor
    · refine (p.pre u).of_iff ?_
      intro N l z W R e
      simp only [testFormula,Fml.Real,env,R.left_pair,R.right_pair]
    · refine (q.pre u).of_iff ?_
      intro N l z W R e
      simp only [testFormula,Fml.Real,env,R.left_pair,R.right_pair]
  | neg p ih =>
    obtain ⟨u,v⟩ := ih a h
    exact ⟨v,u.of_iff (fun _ _ => not_not.symm)⟩
  | and p q ih jh =>
    obtain ⟨u,v⟩ := ih a h
    obtain ⟨r,s⟩ := jh a h
    exact ⟨u.and r,(v.or s).of_iff (fun _ _ => not_and_or.symm)⟩
  | ex j p ih =>
    obtain ⟨u,v⟩ := ih (push a j) (push_pr h j)
    constructor
    · refine u.ex.of_iff ?_
      intro N l z W R e
      simp only [testFormula,Fml.Real,push_env]
    · refine v.all.of_iff ?_
      intro N l z W R e
      simp only [testFormula,Fml.Real,push_env,not_exists]

def slot : Nat → Func
  | 0 => fun R e => R.left e
  | i+1 => fun R e => slot i R (R.right e)

theorem slot_pr (i : Nat) : PR (slot i) := by
  induction i with
  | zero => exact PR.id.left
  | succ i ih => exact ih.comp PR.id.right

theorem tuple (R : RawModel W) (k : Nat) (ρ : Nat → N) :
    ∃ e : N, ∀ i, i < k → env slot R e i = ρ i := by
  induction k generalizing ρ with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih (fun i => ρ (i+1))
    refine ⟨R.pair (ρ 0) t,?_⟩
    rintro (_|i) l
    · exact R.left_pair _ _
    · simp only [env,slot,R.right_pair]
      exact h i (Nat.lt_of_succ_lt_succ l)

def Universal (p : Fml) (W : Nat → N → N → Prop) : Prop :=
  ∀ ρ, p.Real W (fun _ => False) ρ

theorem universal_check (rel : Relations) (p : Fml) :
    Certified (fun {_} _ _ {W} _ _ => Universal p W) := by
  have h := (formula_checks rel p slot slot_pr).1.pre PR.id.right
  refine h.all.of_iff ?_
  intro N l z W R e
  simp only [R.right_pair,testFormula]
  constructor
  · intro u ρ
    obtain ⟨t,v⟩ := tuple R p.bound ρ
    exact (p.real_agree v).mp (u t)
  · exact fun u _ => u _

def AllFacts (s : Set Formula) (W : Nat → N → N → Prop) : Prop :=
  ∀ p ∈ s, Universal p.forget W

theorem finite_check (rel : Relations) (s : Set Formula) (fin : s.Finite) :
    Certified (fun {_} _ _ {W} _ _ => AllFacts s W) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    refine (PR.id.eq PR.id).certified.of_iff ?_
    intro N l z W R e
    simp [AllFacts]
  | @insert p s _ _ ih =>
    refine ((universal_check rel p.forget).and ih).of_iff ?_
    intro N l z W R e
    simp only [AllFacts,Set.forall_mem_insert]

end OneY.PairPTO.ACA.Raw
#print axioms OneY.PairPTO.ACA.Raw.finite_check
