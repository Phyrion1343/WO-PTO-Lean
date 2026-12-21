import OneYTruth.WeakTR.Macro

/-! The standard part of the internal numbers on any externally fixed initial segment. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

def digit (A : Numbers B) : ℕ → N
  | 0 => A.raw.zero
  | n+1 => A.raw.S (digit A n)

noncomputable def slot (A : Numbers B) (n : ℕ) := num A (digit A n)

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
theorem below_slot (A : Numbers B) (n : ℕ) (x : Obj A) :
    mem x (slot A n) ↔ ∃ i, i < n ∧ slot A i = x := by
  induction n with
  | zero =>
    exact iff_of_false (SetTree.zero _ _) (fun ⟨_,p,_⟩ => (Nat.not_lt_zero _ p))
  | succ n ih =>
    change mem x (num A (A.raw.S (digit A n))) ↔ _
    rw [SetTree.successor]
    change mem x (slot A n) ∨ x = slot A n ↔ _
    rw [ih]
    constructor
    · rintro (⟨i,h,l⟩|rfl)
      · exact ⟨i,by omega,l⟩
      exact ⟨n,by omega,rfl⟩
    rintro ⟨i,h,rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|t
    · exact .inr rfl
    exact .inl ⟨i,t,rfl⟩

theorem numeral_ord (A : Numbers B) (n : N) : IsOrd (num A n) :=
  member_ord (omega_ord A) (full A n)

theorem slot_lt (A : Numbers B) (i j : ℕ) :
    mem (slot A i) (slot A j) ↔ i < j := by
  constructor
  · intro h
    by_contra l
    rcases Nat.eq_or_lt_of_le (not_lt.mp l) with rfl|t
    · exact SetTree.irrefl _ h
    have p := (below_slot A i _).mpr ⟨j,t,rfl⟩
    exact SetTree.irrefl _ ((numeral_ord A (digit A i)).1 _ p _ h)
  exact fun p => (below_slot A j _).mpr ⟨_,p,rfl⟩

theorem slot_le (A : Numbers B) (i j : ℕ) :
    Through (slot A i) (slot A j) ↔ i ≤ j := by
  rw [Through,slot_lt]
  constructor
  · rintro (l|e)
    · exact l.le
    by_contra h
    have p := (slot_lt A j i).mpr (not_le.mp h)
    rw [e] at p
    exact SetTree.irrefl _ p
  exact fun h => h.lt_or_eq.imp_right (congrArg (slot A))

theorem index_of_slot (A : Numbers B) {x : Obj A} {n : ℕ} (a : Through x (slot A n)) :
    ∃ i, i ≤ n ∧ slot A i = x := by
  rcases a with v|rfl
  · obtain ⟨i,l,e⟩ := (below_slot A n _).mp v
    exact ⟨i,l.le,e⟩
  exact ⟨n,le_rfl,rfl⟩
end

#print axioms slot_lt
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
