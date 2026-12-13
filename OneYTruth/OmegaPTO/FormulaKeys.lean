import OneYTruth.OmegaPTO.FormulaCode

/-! An arbitrary naming of a countable order by natural numbers.
Numerical comparison is used for indices. The decoded order of the
witness is used for every comparison of finite key coordinates. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Keys

variable {X : Type} [LinearOrder X] {K r n : Nat} {L E : Nat → Prop}

def Names (e : Nat ≃ X) (L : Nat → Prop) : Prop := ∀ i j, L (Nat.pair i j) ↔ e i < e j

namespace Names
variable {e : Nat ≃ X} (a : Names e L)
include a

theorem lt (x y : Nat) :
    (std K r L E).Lt x y ↔ coord e x < coord e y := by
  simp only [Data.Lt,order_nat,show ∀ i j, L (Nat.pair i j) ↔ e i < e j from a]
  change (∃ i, i.succ = x ∧ (0 = y ∨ ∃ j, j.succ = y ∧ e i < e j)) ↔ _
  cases x <;> cases y <;> simp [coord]

theorem le (x y : Nat) :
    (std K r L E).Le x y ↔ ∀ z : X, coord e x = ↑z → z ≤ e y := by
  simp only [Data.Le,order_nat,show ∀ i j, L (Nat.pair i j) ↔ e i < e j from a]
  change (0 = x ∨ ∃ i, i.succ = x ∧ (i = y ∨ e i < e y)) ↔ _
  cases x with
  | zero => simp [coord]
  | succ x =>
    simp only [coord,Nat.zero_ne_add_one,false_or,Nat.succ.injEq,exists_eq_left,
      WithTop.coe_eq_coe,forall_eq']
    rw [le_iff_eq_or_lt,e.injective.eq_iff]

theorem earlier (p q : Nat) :
    (std K r L E).Earlier p q ↔ key e K p < key e K q := by
  simp only [Data.Earlier,num_order,arity_nat,value_nat,a.lt]
  constructor
  · rintro ⟨i,l,hi,prior⟩
    exact ⟨⟨i,l⟩,fun j jlt => congrArg (coord e) (prior j.val jlt),hi⟩
  · rintro ⟨i,prior,hi⟩
    exact ⟨i,i.isLt,hi,fun j jl => coord_inj e (prior ⟨j,jl.trans i.isLt⟩ jl)⟩

theorem fits (q x : Nat) :
    (std K r L E).Fits q x ↔ PTO.Fits (key e K q) (e x) := by
  simp only [Data.Fits,num_order,arity_nat,value_nat,a.le,a.lt,not_lt]
  constructor
  · intro h
    refine ⟨?_,fun i => (h i i.isLt).1⟩
    intro i j le
    rcases le.eq_or_lt with rfl|l
    · exact le_rfl
    · exact (h j j.isLt).2 i l
  · rintro ⟨inc,lim⟩ i hi
    exact ⟨lim ⟨i,hi⟩,fun j l => @inc ⟨j,l.trans hi⟩ ⟨i,hi⟩ l.le⟩

theorem increasing (n f : Nat) :
    (std K r L E).Inc n f ↔ StrictMono (vec e n f) := by
  simp only [PairClause.Reading.Inc,num_order,order_nat,value_nat,show ∀ i j, L (Nat.pair i j) ↔ e i < e j from a]
  exact ⟨fun h _ j ij => h _ _ ij j.isLt,
    fun h i j ij l => @h ⟨i,ij.trans l⟩ ⟨j,l⟩ ij⟩

theorem low (n f b : Nat) :
    (std K r L E).Low n f b ↔ ∀ i, vec e n f i < e b := by
  simp only [PairClause.Reading.Low,num_order,order_nat,value_nat,show ∀ i j, L (Nat.pair i j) ↔ e i < e j from a]
  exact ⟨fun h i => h _ i.isLt,fun h i l => h ⟨i,l⟩⟩

end Names

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.Names.earlier
#print axioms OmegaY.PTO.Sentence.Names.fits
