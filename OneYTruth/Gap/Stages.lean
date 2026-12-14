import OneYTruth.Gap.Single

/-!
# Pointwise calibration implies the supremum comparison

n indexes dimension n+1. The stages are specified by their derivations
and the interpretation of each finite-band sentence. The stronger goal
additionally names a sequence of notation orders and identifies their
types. The intermediate theory need not have the same type as either
neighbour. No ordinal arithmetic on names of theories is used.
-/
namespace OmegaY.PTO.Gap.Stages
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration
open Heap.State
variable {S T : Type} {C : Calculus S} {G : Set S} {D : Calculus T} {E : Set T}

def Covers (C : Calculus S) (G : Set S) (D : Calculus T) (E : Set T) : Prop :=
  ∀ P, Proven C G P → ∃ Q, Proven D E Q ∧ P.otp ≤ Q.otp

def Upper (C : Calculus S) (G : Set S) (k : ℕ) : Prop :=
  ∀ P, Proven C G P → Translates k P.lt

def Lower (C : Calculus S) (G : Set S) (k : ℕ) : Prop :=
  ∀ r, Nonempty (Single.StrongInterpretation C G k r)

variable {k : ℕ}

theorem Upper.bound (a : Upper C G k) : b (k+1) ∈ upperBounds (spectrum C G) := by
  rintro _ ⟨P,p,rfl⟩
  obtain ⟨r,h⟩ := (a P p).realizes
  exact (fair_ceiling (Challenge.compiles h)).trans (fixed_fair_lt k r).le

theorem Lower.reach (a : Lower C G k) (bd : BddAbove (spectrum C G))
    (d : Covers C G D E) (be : BddAbove (spectrum D E)) :
    b (k+1) ≤ woPTO C G ∧ woPTO C G ≤ woPTO D E := by
  constructor
  · apply (fixed_fair_lub k).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨I⟩ := a r
    obtain ⟨P,p,l⟩ := I.witness
    exact l.trans (le_csSup bd ⟨P,p,rfl⟩)
  · apply csSup_le'
    rintro _ ⟨P,p,rfl⟩
    obtain ⟨Q,h,u⟩ := d P p
    exact u.trans (le_csSup be ⟨Q,h,rfl⟩)

theorem exact_stage (a : Lower C G k) (h : Upper C G k) : woPTO C G = b (k+1) := by
  have bd : BddAbove (spectrum C G) := ⟨_,h.bound⟩
  exact le_antisymm (csSup_le' h.bound)
    (a.reach bd (fun P p => ⟨P,p,le_rfl⟩) bd).1

/-- No extra point is required to get the supremum. The two comparisons
are inequalities of *provable* orders with no identity of proof indices. -/
theorem interleave (C : ℕ → Calculus S) (G : ℕ → Set S)
    (D : ℕ → Calculus T) (E : ℕ → Set T)
    (low : ∀ n, Lower (D n) (E n) (n+1))
    (up : ∀ n, Upper (D n) (E n) (n+1))
    (left : ∀ n, Covers (D n) (E n) (C n) (G n))
    (right : ∀ n, Covers (C n) (G n) (D (n+1)) (E (n+1))) :
    (∀ n, woPTO (D n) (E n) = b (n+2)) ∧
    (∀ n, b (n+2) ≤ woPTO (C n) (G n) ∧ woPTO (C n) (G n) ≤ b (n+3)) ∧
    (∀ n, woPTO (C n) (G n) < omegaType) ∧
    (⨆ n, woPTO (C n) (G n)) = omegaType := by
  have bound (n) : b (n+3) ∈ upperBounds (spectrum (C n) (G n)) := by
    rintro _ ⟨P,p,rfl⟩
    obtain ⟨Q,q,l⟩ := right n P p
    exact l.trans ((up (n+1)).bound ⟨Q,q,rfl⟩)
  have lo (n) : b (n+2) ≤ woPTO (C n) (G n) := by
    obtain ⟨a,b⟩ := (low n).reach ⟨_,(up n).bound⟩ (left n) ⟨_,bound n⟩
    exact a.trans b
  have hi (n) : woPTO (C n) (G n) ≤ b (n+3) := csSup_le' (bound n)
  have lt (n) := (hi n).trans_lt (rho_lt (root (n+3)))
  refine ⟨fun n => exact_stage (low n) (up n),fun n => ⟨lo n,hi n⟩,lt,?_⟩
  have lub : IsLUB (Set.range fun n => woPTO (C n) (G n)) omegaType := by
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (lt n).le
    · intro x hx
      apply (seeds_cofinal 2).2
      rintro _ ⟨n,rfl⟩
      exact (lo n).trans (hx ⟨n,rfl⟩)
  exact lub.ciSup_eq

/-- If the proposed finite notation orders are identified with these
seed segments, the pointwise statement and the supremum follow together.
Only the unary calibration is instantiated here. -/
theorem with_notations (C : ℕ → Calculus S) (G : ℕ → Set S)
    (D : ℕ → Calculus T) (E : ℕ → Set T)
    (Y : ℕ → Ordinal.{0}) (unary : Y 0 = type OneY.Numeric.GeneratedLt)
    (higher : ∀ n, Y (n+1) = b (n+3))
    (low : ∀ n, Lower (D n) (E n) (n+1))
    (up : ∀ n, Upper (D n) (E n) (n+1))
    (left : ∀ n, Covers (D n) (E n) (C n) (G n))
    (right : ∀ n, Covers (C n) (G n) (D (n+1)) (E (n+1))) :
    (∀ n, woPTO (D n) (E n) = Y n) ∧
    (∀ n, Y n ≤ woPTO (C n) (G n) ∧ woPTO (C n) (G n) ≤ Y (n+1)) ∧
    (⨆ n, Y n) = omegaType ∧ (⨆ n, woPTO (C n) (G n)) = omegaType := by
  have iden (n : ℕ) : Y n = b (n+2) := by
    cases n with
    | zero => exact unary.trans rank_calibration.2.symm
    | succ n => exact higher n
  obtain ⟨eq,le,_,su⟩ := interleave C G D E low up left right
  refine ⟨fun n => (eq n).trans (iden n).symm,?_,?_,su⟩
  · intro n
    rw [iden,iden]
    exact le n
  · simp_rw [iden]
    exact (seeds_cofinal 2).ciSup_eq

#print axioms exact_stage
#print axioms interleave
#print axioms with_notations
end OmegaY.PTO.Gap.Stages
