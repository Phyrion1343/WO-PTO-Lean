import OneYTruth.ACA.GeoPlanFormula

/-! Reading each clause in an arbitrary interpretation. -/
namespace OneY.PairPTO.ACA.Transfer.PlanLanguage
open Fml PairClause Function Geo Term

variable {N : Type} [LinearOrder N] [Zero N]
   {W : Nat → N → N → Prop} {P : N → Prop} {s : Nat → Nat}
   (C : Chart W s) (edgeIndex : Nat)

def Chart.plan : Plan N where
  width := C.op 0
  pos t i := C.op 1 (C.G.pair t i)
  edge t k p x y := W edgeIndex t (C.G.pair k (C.G.pair p (C.G.pair x y)))

def Chart.atPos (d i : N) := C.op 3 (C.G.pair d i)

section
omit [LinearOrder N] [Zero N]
theorem real_width (t : Term) (ρ : Nat → N) :
    t.width.val C ρ = C.op 0 (t.val C ρ) := rfl
theorem real_pos (t i : Term) (ρ : Nat → N) :
    (t.pos i).val C ρ = C.op 1 (C.G.pair (t.val C ρ) (i.val C ρ)) := rfl
theorem real_entry (d i : Term) (ρ : Nat → N) :
    (d.entry i).val C ρ = C.atPos (d.val C ρ) (i.val C ρ) := rfl
theorem real_next (t : Term) (ρ : Nat → N) :
    t.next.val C ρ = C.op 2 (t.val C ρ) := rfl
theorem real_v (i : Nat) (ρ : Nat → N) : (v i).val C ρ = ρ i := rfl

theorem real_edge (t k p x y : Term) (ρ : Nat → N) :
    (edge s edgeIndex t k p x y).Real W P ρ ↔
    (C.plan edgeIndex).edge (t.val C ρ) (k.val C ρ) (p.val C ρ) (x.val C ρ) (y.val C ρ) :=
  real_atom C _ _ _ _

theorem real_same (a b : Term) (ρ : Nat → N) :
    (same s a b).Real W P ρ ↔ a.val C ρ = b.val C ρ :=
  real_atom C _ _ _ _

end

variable (less : W lessIndex = (· < ·))
include less

omit [Zero N] in
theorem real_lt (a b : Term) (ρ : Nat → N) :
    (lt s a b).Real W P ρ ↔ a.val C ρ < b.val C ρ := by
  rw [lt,real_atom C,read,less]

omit [Zero N] in
theorem real_fixed (a : Term) (ρ : Nat → N) :
    (fixed s a).Real W P ρ ↔ Plan.Fixed (ρ 1) (ρ 2) (a.val C ρ) := by
  rw [fixed,real_alt,Real,real_lt C less,real_lt C less]
  rfl

omit [Zero N] in
set_option maxHeartbeats 1500000 in
theorem real_recover (ρ : Nat → N) :
    let A := C.plan edgeIndex
    let E := C.atPos (ρ 5)
    (recover s edgeIndex).Real W P ρ ↔
    ∀ l p x y, A.edge (C.op 2 (ρ 0)) l p x y → ¬ y < ρ 2 →
      (Plan.Fixed (ρ 1) (ρ 2) x ∧ ∃ q, ¬ q < p ∧ q < A.width (C.op 2 (ρ 0)) ∧
        Plan.Fixed (ρ 1) (ρ 2) q ∧ A.edge (ρ 0) l (E q) (E x) (E y)) ∨
      (y = ρ 2 ∧ x < ρ 2 ∧ E (ρ 2) = ρ 1 ∧ A.edge (ρ 0) l p x (ρ 2) ∧
        (l < ρ 4 ∨ (l = ρ 4 ∧ p < ρ 3))) := by
  simp only [recover,real_all,real_arr,real_alt,Real,real_edge C,real_same C,
    real_fixed C less,real_lt C less,real_entry,real_width,real_next,real_v]
  simp
  exact Iff.rfl

omit [Zero N] in
set_option maxHeartbeats 1500000 in
theorem real_fire (ρ : Nat → N) :
    (fire s edgeIndex).Real W P ρ ↔
    (C.plan edgeIndex).Fire (C.op 2) C.atPos (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
  simp only [fire,real_all,real_arr,Real,real_edge C,real_same C,real_fixed C less,
    real_lt C less,real_recover C _ less,real_entry,real_width,real_next,real_pos,real_v]
  simp only [update_self]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · exact fun h => ⟨h.cut,h.valid,h.pay,h.same,h.after,h.sorted,h.named,h.copy,h.recover⟩

set_option maxHeartbeats 2000000 in
theorem real_body (L K : Nat) (z : ∀ i : N, 0 ≤ i) (ρ : Nat → N) :
    (body s edgeIndex L K).Real W P ρ ↔
    (C.plan edgeIndex).Valid (C.op 2) C.atPos (W L) (fun x => W K x x) := by
  simp only [body,basic,transition,real_all,real_arr,real_alt,Real,real_edge C,real_same C,
    real_lt C less,real_fire C _ less,real_atom C,read,real_width,real_next,real_pos,real_v]
  simp (disch := decide) only [update_self,update_of_ne]
  constructor
  · rintro ⟨⟨a,b,c,d,e,f⟩,g⟩
    exact ⟨a 0 (fun j => not_lt.mpr (z j)),b,c,d,e,f,g⟩
  · intro h
    refine ⟨⟨?_,h.shape,h.born,h.mono,h.slot,h.order⟩,h.step⟩
    intro i hi
    rw [le_antisymm (not_lt.mp (hi 0)) (z i)]
    exact h.seed

end OneY.PairPTO.ACA.Transfer.PlanLanguage
