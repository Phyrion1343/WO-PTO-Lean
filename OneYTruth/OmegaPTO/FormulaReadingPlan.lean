import OneYTruth.OmegaPTO.FormulaSyntax

/-! Each key test and the recovery law are read in an arbitrary
interpretation of the arithmetic operations in the chart. -/
namespace OmegaY.PTO.Sentence.Local.Syntax
open OneY.PairPTO.ACA Geo Fml Transfer PlanLanguage Term Function

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} {P : N → Prop}
  {s : Nat → Nat} {K r : N} (C : Chart W s)
  (less : W lessIndex = (· < ·)) (zero : ∀ i, C.op 6 i = 0)
  (arity_eq : ∀ i, C.op 4 i = K) (layers_eq : ∀ i, C.op 5 i = r)

omit [LinearOrder N] in
include zero in
theorem real_zero (ρ : Nat → N) : z.val C ρ = 0 := zero _
omit [LinearOrder N] [Zero N] in
include arity_eq in
theorem real_arity (ρ : Nat → N) : arity.val C ρ = K := arity_eq _
omit [LinearOrder N] [Zero N] in
include layers_eq in
theorem real_layers (ρ : Nat → N) : layers.val C ρ = r := layers_eq _

include zero less

theorem real_smaller (p i q j : Nat) (hp : p < 14) (hi : i < 14) (hq : q < 14)
    (hj : j < 14) (ρ : Nat → N) :
    (smaller s p i q j).Real W P ρ ↔
      Smaller (C.op 2) (C.atPos (ρ p) (ρ i)) (C.atPos (ρ q) (ρ j)) := by
  simp only [smaller,Smaller,real_alt,Real,real_same C,real_zero C zero,real_lt C less,
    real_entry,real_next,real_v]
  simp (disch := omega) only [update_self,update_of_ne]

include arity_eq

theorem real_fits (p x : Nat) (hp : p < 12) (hx : x < 12) (ρ : Nat → N) :
    (fits s p x).Real W P ρ ↔ Fits (C.op 2) C.atPos K (ρ p) (ρ x) := by
  simp (disch := omega) only [fits,Fits,real_all,real_arr,real_alt,Real,real_same C,
    real_smaller C less zero,real_zero C zero,real_lt C less,
    real_arity C arity_eq,real_entry,real_next,real_v]
  simp (disch := omega) only [update_self,update_of_ne]

theorem real_earlier (p q : Nat) (hp : p < 12) (hq : q < 12) (ρ : Nat → N) :
    (earlier s p q).Real W P ρ ↔ Earlier (C.op 2) C.atPos K (ρ p) (ρ q) := by
  simp (disch := omega) only [earlier,Earlier,real_all,real_arr,Real,real_same C,
    real_smaller C less zero,real_lt C less,real_arity C arity_eq,real_entry,real_v]
  simp (disch := omega) only [update_self,update_of_ne]

theorem real_below (p q : Nat) (hp : p < 12) (hq : q < 12) (ρ : Nat → N) :
    (below s p q).Real W P ρ ↔ Below (C.op 2) C.atPos K (ρ p) (ρ q) := by
  simp (disch := omega) only [below,Below,real_all,real_arr,real_alt,real_same C,
    real_earlier C less zero arity_eq,real_lt C less,real_arity C arity_eq,real_entry,real_v]
  simp (disch := omega) only [update_self,update_of_ne]

theorem real_fromOld (ρ : Nat → N) :
    (fromOld s).Real W P ρ ↔ FromOld (C.op 2) C.atPos K (ρ 1) (ρ 2) (ρ 5) (ρ 10) (ρ 11) := by
  simp only [fromOld,FromOld,real_all,real_arr,real_alt,Real,real_same C,real_fixed C less,
    real_lt C less,real_arity C arity_eq,real_zero C zero,real_entry,real_next,real_v]
  simp (disch := decide) only [update_self,update_of_ne]

set_option maxHeartbeats 2000000 in
theorem real_recovery (e : Nat) (ρ : Nat → N) :
    let A := C.plan e
    let E := C.atPos (ρ 5)
    (recovery s e).Real W P ρ ↔
    ∀ l p x y, A.edge (C.op 2 (ρ 0)) l p x y → ¬ y < ρ 2 →
      (Plan.Fixed (ρ 1) (ρ 2) x ∧ ∃ v q, Fits (C.op 2) C.atPos K v x ∧
        Below (C.op 2) C.atPos K p v ∧ FromOld (C.op 2) C.atPos K (ρ 1) (ρ 2) (ρ 5) v q ∧
        A.edge (ρ 0) l q (E x) (E y)) ∨
      (y = ρ 2 ∧ x < ρ 2 ∧ E (ρ 2) = ρ 1 ∧ A.edge (ρ 0) l p x (ρ 2) ∧
        (l < ρ 4 ∨ (l = ρ 4 ∧ Earlier (C.op 2) C.atPos K p (ρ 3)))) := by
  simp (disch := decide) only [recovery,real_all,real_arr,real_alt,Real,real_edge C,
    real_same C,real_fixed C less,real_lt C less,real_entry,real_next,real_v,
    real_fits C less zero arity_eq,real_below C less zero arity_eq,
    real_fromOld C less zero arity_eq,real_earlier C less zero arity_eq]
  simp (disch := decide) only [update_self,update_of_ne]

set_option maxHeartbeats 1800000 in
theorem real_action (e : Nat) (ρ : Nat → N) :
    (action s e).Real W P ρ ↔
      Fire (C.plan e) (C.op 2) C.atPos K (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
  simp only [action,real_all,real_arr,Real,real_edge C,real_same C,real_fixed C less,
    real_lt C less,real_recovery C less zero arity_eq,real_entry,real_width,real_next,real_pos,real_v]
  simp (disch := decide) only [update_self,update_of_ne]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · exact fun h => ⟨h.cut,h.valid,h.pay,h.same,h.after,h.sorted,h.named,h.copy,h.recover⟩

include layers_eq in
set_option maxHeartbeats 2200000 in
theorem real_laws (e L : Nat) (h : ∀ i : N, 0 ≤ i) (ρ : Nat → N) :
    (laws s e L).Real W P ρ ↔ Valid (C.plan e) (C.op 2) C.atPos K r (W L) := by
  simp (disch := decide) only [laws,main,step,real_all,real_arr,Real,real_edge C,
    real_same C,real_lt C less,real_action C less zero arity_eq,real_fits C less zero arity_eq,
    real_atom C,PlanLanguage.read,real_width,real_layers C layers_eq,real_next,real_pos,real_v]
  simp (disch := decide) only [update_self,update_of_ne]
  constructor
  · rintro ⟨⟨a,b,c,d,t,f⟩,g⟩
    exact ⟨a 0 (fun j => not_lt.mpr (h j)),b,c,d,t,f,g⟩
  · intro a
    refine ⟨⟨?_,a.shape,a.born,a.mono,a.slot,a.order⟩,a.step⟩
    intro i hi
    rw [le_antisymm (not_lt.mp (hi 0)) (h i)]
    exact a.seed

end OmegaY.PTO.Sentence.Local.Syntax
#print axioms OmegaY.PTO.Sentence.Local.Syntax.real_laws
