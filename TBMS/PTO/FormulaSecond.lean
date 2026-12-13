import TBMS.PTO.FormulaReading
import OneYTruth.ACA.Raw
import OneYTruth.ACA.Separation
import OneYTruth.ACA.Second


namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second Formula Function Raw

def symbols (lt atom level : Nat) : Nat → Nat
  | 0 => lt
  | 1 => atom
  | 2 => lessIndex
  | 3 => fstIndex
  | 4 => sndIndex
  | 5 => lookupIndex
  | 6 => level
  | _ => lt

def setVar (i : Nat) := if i = 6 then 2 else i

def coded (X x y : Nat) : Formula :=
  .ex 30 (.and (.rel fstIndex 30 x) (.and (.rel sndIndex 30 y) (.mem 30 X)))

def copy : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 ∨ i = 6 then coded (setVar i) x y else .rel (symbols 0 0 0 i) x y
  | .pred x => .eq x x
  | .neg p => .neg (copy p)
  | .and p q => .and (copy p) (copy q)
  | .ex x p => .ex x (copy p)

def wellFounded : Formula :=
  allSet 2 (.imp
    (all 0 (.imp (all 1 (.imp (coded 0 1 0) (.mem 1 2))) (.mem 0 2)))
    (all 0 (.mem 0 2)))

theorem copy_support (p : Fml)
    (scope : List Nat) (ok : safe scope p = true) (b : Bool) (a : Nat)
    (fr : (copy p).free b a) : if b then a < 3 else a ∈ scope := by
  induction p generalizing scope with
  | eq x y =>
    simp [safe] at ok
    rcases (show b = false ∧ (a = x ∨ a = y) from fr) with ⟨rfl,rfl|rfl⟩
    · exact ok.1
    · exact ok.2
  | rel i x y =>
    simp [safe] at ok
    by_cases e : i < 2 ∨ i = 6
    · rw [copy,if_pos e] at fr
      cases b <;> simp [coded,free] at fr ⊢
      · rcases fr with ⟨w,(u|u)|(u|u)|u⟩
        · contradiction
        · exact u.symm ▸ ok.1.2
        · contradiction
        · exact u.symm ▸ ok.2
        · contradiction
      · unfold setVar at fr; split at fr <;> omega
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

def language (W : Nat → N → N → Prop) (L E Q : N → Prop) :
    Nat → N → N → Prop := fun i =>
  if i = 0 then decode W L else if i = 1 then decode W E else if i = 6 then decode W Q else W (symbols 0 0 0 i)

theorem real_decode (P : N → Prop)
    (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    (copy p).Real W D ρ η ↔ p.Real (language W (η 0) (η 1) (η 2)) P ρ := by
  induction p generalizing scope ρ with
  | eq x y => rfl
  | rel i x y =>
    simp [safe] at ok
    rw [copy]
    by_cases e : i < 2 ∨ i = 6
    · rw [if_pos e,real_coded ok.1.1.2.1 ok.1.1.2.2]
      rcases (show i = 0 ∨ i = 1 ∨ i = 6 by omega) with rfl|rfl|rfl <;> rfl
    · rw [if_neg e, Real, Fml.Real, language, if_neg (show i ≠ 0 by omega),
        if_neg (show i ≠ 1 by omega),if_neg (show i ≠ 6 by omega)]
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih scope ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih scope ok.1) (jh scope ok.2)
  | ex x p ih => exact exists_congr fun _ => ih (x :: scope) ok

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.real_decode
