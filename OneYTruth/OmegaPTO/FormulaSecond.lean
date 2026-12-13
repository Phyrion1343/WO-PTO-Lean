import OneYTruth.OmegaPTO.FormulaReading
import OneYTruth.ACA.Raw
import OneYTruth.ACA.Separation
import OneYTruth.ACA.Second

/-! The closed sentence is effective in the *external* arity and
layer bound. Every arithmetic operation is named by a concrete Raw
program. The two bound set variables code the candidate linear order
and the positive atom table, with relative induction on the former. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Second Formula Function Raw

def symbols (K r lt atom : Nat) : Nat → Nat
  | 0 => lt
  | 1 => atom
  | 2 => lessIndex
  | 3 => fstIndex
  | 4 => sndIndex
  | 5 => lookupIndex
  | 6 => runIndex (.const r)
  | 7 => runIndex (.const K)
  | 8 => zeroIndex
  | 9 => succIndex
  | _ => lt

def coded (X x y : Nat) : Formula :=
  .ex 30 (.and (.rel fstIndex 30 x) (.and (.rel sndIndex 30 y) (.mem 30 X)))

def copy (K r : Nat) : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 then coded i x y else .rel (symbols K r 0 0 i) x y
  | .pred x => .eq x x
  | .neg p => .neg (copy K r p)
  | .and p q => .and (copy K r p) (copy K r q)
  | .ex x p => .ex x (copy K r p)

def wellFounded : Formula :=
  allSet 2 (.imp
    (all 0 (.imp (all 1 (.imp (coded 0 1 0) (.mem 1 2))) (.mem 0 2)))
    (all 0 (.mem 0 2)))

theorem copy_support (K r : Nat) (p : Fml)
    (scope : List Nat) (ok : safe scope p = true) (b : Bool) (a : Nat)
    (fr : (copy K r p).free b a) : if b then a < 2 else a ∈ scope := by
  induction p generalizing scope with
  | eq x y =>
    simp [safe] at ok
    rcases (show b = false ∧ (a = x ∨ a = y) from fr) with ⟨rfl,rfl|rfl⟩
    · exact ok.1
    · exact ok.2
  | rel i x y =>
    simp [safe] at ok
    by_cases e : i < 2
    · cases b <;> simp [copy,e,coded,free] at fr ⊢
      · rcases fr with ⟨w,(u|u)|(u|u)|u⟩
        · contradiction
        · exact u.symm ▸ ok.1.2
        · contradiction
        · exact u.symm ▸ ok.2
        · contradiction
      · omega
    · rw [copy,if_neg e] at fr
      rcases (show b = false ∧ (a = x ∨ a = y) from fr) with ⟨rfl,rfl|rfl⟩
      · exact ok.1.2
      · exact ok.2
  | pred x => contradiction
  | neg p ih => exact ih scope ok fr
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact fr.elim (ih scope ok.1) (jh scope ok.2)
  | ex x p ih =>
    have mem := ih (x :: scope) ok fr.2
    cases b
    · simp only [Bool.false_eq_true,if_false,List.mem_cons] at mem
      exact mem.resolve_left (fr.1 rfl)
    · exact mem

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : Nat → N} {η : Nat → N → Prop}

def decode (W : Nat → N → N → Prop) (U : N → Prop) (x y : N) : Prop :=
  ∃ z, W fstIndex z x ∧ W sndIndex z y ∧ U z

theorem real_coded {x y X : Nat} (hx : x < 30) (hy : y < 30) :
    (coded X x y).Real W D ρ η ↔ decode W (η X) (ρ x) (ρ y) := by
  simp [coded,Real,decode,hx.ne,hy.ne]

theorem real_wellFounded :
    wellFounded.Real W D ρ η ↔ Induct D (decode W (η 0)) := by
  simp only [wellFounded, real_allSet, real_imp, real_all,
    real_coded (show 1 < 30 by decide) (show 0 < 30 by decide)]
  simp [Real,Induct]

def language (W : Nat → N → N → Prop) (K r : Nat) (L E : N → Prop) :
    Nat → N → N → Prop := fun i =>
  if i = 0 then decode W L else if i = 1 then decode W E else W (symbols K r 0 0 i)

theorem real_decode (P : N → Prop) (K r : Nat)
    (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    (copy K r p).Real W D ρ η ↔ p.Real (language W K r (η 0) (η 1)) P ρ := by
  induction p generalizing scope ρ with
  | eq x y => rfl
  | rel i x y =>
    simp [safe] at ok
    rw [copy]
    by_cases e : i < 2
    · rw [if_pos e,real_coded ok.1.1.2.1 ok.1.1.2.2]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    · rw [if_neg e, Real, Fml.Real, language, if_neg (show i ≠ 0 by omega),
        if_neg (show i ≠ 1 by omega)]
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih scope ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih scope ok.1) (jh scope ok.2)
  | ex x p ih => exact exists_congr fun _ => ih (x :: scope) ok

theorem real_copy {lt atom : Nat} (P : N → Prop) (K r : Nat)
    (hl : decode W (η 0) = W lt) (he : decode W (η 1) = W atom)
    (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    (copy K r p).Real W D ρ η ↔ p.Real (W ∘ symbols K r lt atom) P ρ := by
  induction p generalizing scope ρ with
  | eq x y => rfl
  | rel i x y =>
    simp [safe] at ok
    rw [copy]
    by_cases e : i < 2
    · rw [if_pos e,real_coded ok.1.1.2.1 ok.1.1.2.2]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · rw [hl];rfl
      · rw [he];rfl
    · rw [if_neg e]
      have lim : i < 10 := ok.1.1.1
      have same : symbols K r 0 0 i = symbols K r lt atom i := by
        rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega)
          with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [same]
      rfl
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih scope ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih scope ok.1) (jh scope ok.2)
  | ex x p ih => exact exists_congr fun _ => ih (x :: scope) ok



def reflection (K r : Nat) : Formula :=
  .exSet 0 (.exSet 1 (.and (copy K r body) wellFounded))

theorem real_reflection {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {ρ : Nat → N} {η : Nat → N → Prop} (P : N → Prop) (K r : Nat) :
    (reflection K r).Real W D ρ η ↔ ∃ L, D L ∧ ∃ E, D E ∧
      body.Real (language W K r L E) P ρ ∧ Induct D (decode W L) := by
  simp only [reflection,Real,real_decode P K r _ _ safe_body,real_wellFounded]
  simp

theorem reflection_closed (K r : Nat) (b : Bool) (a : Nat) :
    ¬(reflection K r).free b a := by
  intro fr
  rcases (show (b = true → a ≠ 0) ∧ (b = true → a ≠ 1) ∧
      ((copy K r body).free b a ∨ wellFounded.free b a)
      from fr) with ⟨u,v,h|h⟩
  · have e := copy_support K r _ _ safe_body b a h
    cases b <;> simp at u v e
    omega
  · cases b <;> simp [wellFounded, allSet, all, imp, coded, free] at u v h
    all_goals omega

/-- Actual finite layer scheme indexed from zero. -/
def scheme (K n : Nat) := reflection K (n+1)

theorem scheme_closed (K n : Nat) (b : Bool) (a : Nat) :
    ¬(scheme K n).free b a := reflection_closed _ _ b a

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.reflection_closed
#print axioms OmegaY.PTO.Sentence.real_reflection
