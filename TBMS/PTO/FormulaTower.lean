import TBMS.PTO.FormulaSecond

/-! One fixed layer uses input order set 2 and existential output
order and graph sets 0 and 1. Before descending into a subformula
we bind set 2 afresh with the required order. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second Formula Function Raw

def equivalent (p q : Formula) := (p.imp q).and (q.imp p)
def equalSets := all 0 (equivalent (.mem 0 2) (.mem 0 0))
def natural := all 0 (all 1 (equivalent (coded 2 0 1) (.rel lessIndex 0 1)))

def more (p : Formula) : Formula :=
  .exSet 0 (.exSet 1 (.and (copy body) (.and wellFounded (.exSet 2 (.and equalSets p)))))

def chain : Nat → Formula
  | 0 => all 0 (.eq 0 0)
  | d+1 => more (chain d)

def scheme (d : Nat) : Formula := .exSet 2 (.and natural (chain (d+1)))
def theory : Set Formula := Set.range scheme

theorem chain_closed (d : Nat) (b : Bool) (a : Nat) (fr : (chain d).free b a) :
    b = true ∧ a = 2 := by
  induction d with
  | zero => cases b <;> simp [chain, all, free] at fr
  | succ d ih =>
    rw [chain,more] at fr
    rcases (show (b = true → a ≠ 0) ∧ (b = true → a ≠ 1) ∧
      ((copy body).free b a ∨ (wellFounded.free b a ∨ (b = true → a ≠ 2) ∧
      (equalSets.free b a ∨ (chain d).free b a))) from fr) with ⟨u,v,h|h|⟨z,h|h⟩⟩
    · have e := copy_support _ _ safe_body b a h
      cases b <;> simp at u v e ⊢
      omega
    · cases b <;> simp [wellFounded, allSet, all, imp, coded, free] at u v h
      all_goals omega
    · cases b <;> simp [equalSets, equivalent, all, imp, free] at u v z h
      all_goals omega
    · exact ih h

theorem scheme_closed (d : Nat) (b : Bool) (a : Nat) :
    ¬(scheme d).free b a := by
  rintro ⟨u,h|h⟩
  · cases b <;> simp [natural,equivalent,all,imp,coded,free] at u h
    all_goals omega
  · exact u (chain_closed _ _ _ h).1 (chain_closed _ _ _ h).2

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : Nat → N} {η : Nat → N → Prop}

theorem real_equivalent (p q : Formula) :
    (equivalent p q).Real W D ρ η ↔ (p.Real W D ρ η ↔ q.Real W D ρ η) := by
  simp only [equivalent, Real,real_imp]; tauto

theorem real_equalSets : equalSets.Real W D ρ η ↔ η 2 = η 0 := by
  simp only [equalSets,real_all,real_equivalent]
  simp [Real,funext_iff]

theorem real_natural : natural.Real W D ρ η ↔ decode W (η 2) = W lessIndex := by
  simp only [natural,real_all,real_equivalent,
    real_coded (show 0 < 30 by decide) (show 1 < 30 by decide)]
  simp [Real,funext_iff]

def Chain (W : Nat → N → N → Prop) (D : (N → Prop) → Prop) (ρ : Nat → N) :
    Nat → (N → Prop) → Prop
  | 0, _ => True
  | d+1, Q => ∃ L, D L ∧ ∃ E, D E ∧
      body.Real (language W L E Q) (fun _ => False) ρ ∧
      Induct D (decode W L) ∧ Chain W D ρ d L

theorem real_chain (d : Nat) : (chain d).Real W D ρ η ↔ Chain W D ρ d (η 2) := by
  induction d generalizing η with
  | zero => simp [chain,Real,Chain]
  | succ d ih =>
    simp only [chain,more,Real,real_decode (fun _ => False) _ _ safe_body,
      real_wellFounded,real_equalSets,ih,Chain]
    simp
    constructor
    · rintro ⟨L,l,E,e,b,w,_,p⟩
      exact ⟨L,l,E,e,b,w,p⟩
    · rintro ⟨L,l,E,e,b,w,p⟩
      exact ⟨L,l,E,e,b,w,l,p⟩

theorem real_scheme (d : Nat) : (scheme d).Real W D ρ η ↔
    ∃ Q, D Q ∧ decode W Q = W lessIndex ∧ Chain W D ρ (d+1) Q := by
  simp only [scheme,Real,real_natural,real_chain]
  simp

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.real_scheme
#print axioms TBMS.PTO.Sentence.scheme_closed
