import OneYTruth.ACA.Second
import OneYTruth.ACA.Separation
import OneYTruth.ACA.GeoPairTruth

/-!
# A closed sentence for the finite reflection pair

The number variables in the original clause are below 30. Set names
0 and 1 respectively code the witness order and its positive atoms.
The extra bound number variable 30 unpacks a pair and the auxiliary set
variable 2 is used only for induction along the witness order.
-/
namespace OneY.PairPTO.ACA.Second
open Formula Function PairClause

namespace PairSyntax

noncomputable def coded (X x y : Nat) : Formula :=
  .ex 30 (.and (.rel leftIndex 30 x) (.and (.rel rightIndex 30 y) (.mem 30 X)))

noncomputable def copy (r : Nat) : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 then coded i x y else .rel (symbols r 0 0 i) x y
  | .pred x => .eq x x
  | .neg p => .neg (copy r p)
  | .and p q => .and (copy r p) (copy r q)
  | .ex x p => .ex x (copy r p)

noncomputable def wellFounded : Formula :=
  allSet 2 (.imp
    (all 0 (.imp (all 1 (.imp (coded 0 1 0) (.mem 1 2))) (.mem 0 2)))
    (all 0 (.mem 0 2)))

/-- Check every number occurrence is bound, no argument to a relation
can be captured by 30, and the seven relation slots suffice. -/
def safe (scope : List Nat) : Fml → Bool
  | .eq x y => scope.contains x && scope.contains y
  | .rel i x y => decide (i < 7 ∧ x < 30 ∧ y < 30) && scope.contains x && scope.contains y
  | .pred _ => false
  | .neg p => safe scope p
  | .and p q => safe scope p && safe scope q
  | .ex x p => safe (x :: scope) p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem safe_body : safe [] PairClause.body = true := by decide +kernel

theorem copy_support (r : Nat) (p : Fml)
    (scope : List Nat) (ok : safe scope p = true) (b : Bool) (a : Nat)
    (fr : (copy r p).free b a) : if b then a < 2 else a ∈ scope := by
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
  ∃ z, W leftIndex z x ∧ W rightIndex z y ∧ U z

theorem real_coded {x y X : Nat} (hx : x < 30) (hy : y < 30) :
    (coded X x y).Real W D ρ η ↔ decode W (η X) (ρ x) (ρ y) := by
  simp [coded,Real,decode,hx.ne,hy.ne]

theorem real_wellFounded :
    wellFounded.Real W D ρ η ↔ Induct D (decode W (η 0)) := by
  simp only [wellFounded, real_allSet, real_imp, real_all,
    real_coded (show 1 < 30 by decide) (show 0 < 30 by decide)]
  simp [Real,Induct]

def language (W : Nat → N → N → Prop) (r : Nat) (L E : N → Prop) :
    Nat → N → N → Prop := fun i =>
  if i = 0 then decode W L else if i = 1 then decode W E else W (symbols r 0 0 i)

theorem real_decode (P : N → Prop) (r : Nat)
    (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    (copy r p).Real W D ρ η ↔ p.Real (language W r (η 0) (η 1)) P ρ := by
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

theorem real_copy {lt atom : Nat} (P : N → Prop) (r : Nat)
    (hl : decode W (η 0) = W lt) (he : decode W (η 1) = W atom)
    (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    (copy r p).Real W D ρ η ↔ p.Real (W ∘ symbols r lt atom) P ρ := by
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
      have lim : i < 7 := ok.1.1.1
      have same : symbols r 0 0 i = symbols r lt atom i := by
        rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega)
          with rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [same]
      rfl
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih scope ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih scope ok.1) (jh scope ok.2)
  | ex x p ih => exact exists_congr fun _ => ih (x :: scope) ok

end PairSyntax
open PairSyntax

noncomputable def reflection (r : Nat) : Formula :=
  .exSet 0 (.exSet 1 (.and (copy r PairClause.body) wellFounded))

theorem real_reflection {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {ρ : Nat → N} {η : Nat → N → Prop} (P : N → Prop) (r : Nat) :
    (reflection r).Real W D ρ η ↔ ∃ L, D L ∧ ∃ E, D E ∧
      PairClause.body.Real (language W r L E) P ρ ∧ Induct D (decode W L) := by
  simp only [reflection,Real,real_decode P r _ _ safe_body,real_wellFounded]
  simp

theorem reflection_closed (r : Nat) (b : Bool) (a : Nat) :
    ¬(reflection r).free b a := by
  intro fr
  rcases (show (b = true → a ≠ 0) ∧ (b = true → a ≠ 1) ∧
      ((copy r PairClause.body).free b a ∨ wellFounded.free b a)
      from fr) with ⟨u,v,h|h⟩
  · have e := copy_support r _ _ safe_body b a h
    cases b <;> simp at u v e
    omega
  · cases b <;> simp [wellFounded, allSet, all, imp, coded, free] at u v h
    all_goals omega

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {P : N → Prop}

theorem reflection_intro (h : Transfer standard W P) (r lt i : Nat)
    (facts : ∀ ρ, PairClause.body.Real (W ∘ symbols r lt i) P ρ)
    (ti : Induct (Definable W P) (W lt)) :
    Valid W (Definable W P) (reflection r) := by
  obtain ⟨L,l,hl⟩ := h.graph_set lt
  obtain ⟨E,e,he⟩ := h.graph_set i
  intro ρ η _
  let η' := update (update η 0 L) 1 E
  have eqL : decode W (η' 0) = W lt := by
    simp only [η',update_of_ne (show 0 ≠ 1 by decide),update_self]
    exact funext fun x => funext fun y => propext (hl x y)
  have eqE : decode W (η' 1) = W i := by
    simp only [η',update_self]
    exact funext fun x => funext fun y => propext (he x y)
  refine ⟨L,l,E,e,?_,?_⟩
  · exact (real_copy P r eqL eqE _ _ safe_body).mpr (facts ρ)
  · apply real_wellFounded.mpr
    change Induct _ (decode W (η' 0))
    rwa [eqL]

theorem reflection_of_ti (h : Transfer standard W P) (n : Nat)
    (ti : Induct (Definable W P) (W (indexOf (Calibration.pair n).index))) :
    Valid W (Definable W P) (reflection (n+1)) :=
  reflection_intro h (n+1) (indexOf (Calibration.pair n).index) (atomIndex (n+1))
    (h.pair_witness n) ti

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.reflection_closed
#print axioms OneY.PairPTO.ACA.Second.real_reflection
#print axioms OneY.PairPTO.ACA.Second.reflection_intro
#print axioms OneY.PairPTO.ACA.Second.reflection_of_ti

