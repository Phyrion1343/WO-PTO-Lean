import TBMS.PTO.FormulaSyntax

/-! The recovery laws are read in an arbitrary
interpretation of the arithmetic operations in the chart. -/
namespace TBMS.PTO.Sentence.Local.Syntax
open OneY.PairPTO.ACA Geo Fml Transfer PlanLanguage Term Function

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} {P : N → Prop}
  {s : Nat → Nat} (C : Chart W s)
  (less : W lessIndex = (· < ·)) (zero : ∀ i, C.op 6 i = 0)


omit [LinearOrder N] in
include zero in
theorem real_zero (ρ : Nat → N) : z.val C ρ = 0 := zero _
include zero less

set_option maxHeartbeats 2000000 in
theorem real_recovery (e Q : Nat) (ρ : Nat → N) :
    let A := C.plan e
    let E := C.atPos (ρ 5)
    (recovery s e Q).Real W P ρ ↔
    ∀ i p x y, A.edge (C.op 2 (ρ 0)) i p x y →
      (y < ρ 2 ∧ A.edge (ρ 0) i 0 x y) ∨
      (y = ρ 2 ∧ x < ρ 2 ∧ E (ρ 2) = ρ 1 ∧ A.edge (ρ 0) i 0 x (ρ 2) ∧ W Q i (ρ 3)) ∨
      (Plan.Fixed (ρ 1) (ρ 2) x ∧ Plan.Fixed (ρ 1) (ρ 2) y ∧
       Recover A (C.op 2) (W Q) (ρ 0) i (E x) (E y)) := by
  simp (disch := decide) only [recovery,real_all,real_arr,real_alt,Real,real_edge C,
    real_same C,real_fixed C less,real_lt C less,real_entry,real_next,real_v,
    real_pos,real_atom C,PlanLanguage.read,Recover,real_zero C zero]
  simp (disch := decide) only [update_self,update_of_ne]
  rfl

set_option maxHeartbeats 1800000 in
theorem real_action (e Q : Nat) (ρ : Nat → N) :
    (action s e Q).Real W P ρ ↔
      Fire (C.plan e) (C.op 2) C.atPos (W Q) (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 5) := by
  simp only [action,real_all,real_arr,Real,real_edge C,real_same C,real_fixed C less,
    real_lt C less,real_recovery C less zero,real_zero C zero,real_entry,real_width,real_next,real_pos,real_v]
  simp (disch := decide) only [update_self,update_of_ne]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · exact fun h => ⟨h.cut,h.valid,h.pay,h.same,h.after,h.sorted,h.named,h.recover⟩

set_option maxHeartbeats 2200000 in
theorem real_laws (e Q L : Nat) (ρ : Nat → N) :
    (laws s e Q L).Real W P ρ ↔ Valid (C.plan e) (C.op 2) C.atPos (W Q) (W L) := by
  simp (disch := decide) only [laws,main,step,real_all,real_arr,Real,real_edge C,
    real_same C,real_lt C less,real_action C less zero,
    real_atom C,PlanLanguage.read,real_width,real_zero C zero,real_next,real_pos,real_v]
  simp (disch := decide) only [update_self,update_of_ne]
  constructor
  · rintro ⟨⟨⟨a,h,i⟩,b,c,d,t,f⟩,g⟩
    exact ⟨a,h,i,b,c,d,t,f,g⟩
  · intro a
    exact ⟨⟨⟨a.seed,a.pos0,a.pos1⟩,a.shape,a.born,a.mono,a.slot,a.order⟩,a.step⟩

end TBMS.PTO.Sentence.Local.Syntax
#print axioms TBMS.PTO.Sentence.Local.Syntax.real_laws

