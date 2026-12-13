import OneYTruth.ACA.Second
import OneYTruth.ACA.GeoBridge
import OneYTruth.ACA.Separation

/-!
# The geometric axiom as a closed two-sorted sentence

A counterexample is an admitted set of states containing some initial
table and giving every member a successor in the set. The conversion
to an infinite run uses least-number choice and iteration *inside* the
number model. Conversely the range of a run is an admitted set.
-/
namespace OneY.PairPTO.ACA.Second
open Formula Geo

/-- The two binary symbols are the initial-table graph and the one-round
relation. The set variable names a set of states. -/
def noLiveSet (initial step : Nat) : Formula :=
  .neg (.exSet 0 (.and
    (.ex 0 (.ex 1 (.and (.rel initial 0 1) (.mem 1 0))))
    (all 0 (.imp (.mem 0 0) (.ex 1 (.and (.rel step 0 1) (.mem 1 0)))))))

noncomputable def geometric (s : Nat) : Formula := noLiveSet (startIndex s) (roundIndex s)

theorem noLiveSet_closed (initial step : Nat) (b : Bool) (i : Nat) :
    ¬ (noLiveSet initial step).free b i := by
  cases b <;> simp [noLiveSet, all, imp, free]
  omega

theorem geometric_closed (s : Nat) (b : Bool) (i : Nat) : ¬ (geometric s).free b i :=
  noLiveSet_closed _ _ b i

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop}
  {D : (N → Prop) → Prop} {ρ : Nat → N} {η : Nat → N → Prop}

/-- This computation of the truth condition does not require induction or
closure assumptions on the number or set domain. -/
theorem real_noLiveSet (initial step : Nat) :
    (noLiveSet initial step).Real W D ρ η ↔
      ¬ ∃ A, D A ∧ (∃ n x, W initial n x ∧ A x) ∧
        ∀ x, A x → ∃ y, W step x y ∧ A y := by
  simp [noLiveSet, Formula.Real]

theorem valid_noLiveSet [Nonempty N] {U : N → Prop} (hu : D U) (initial step : Nat) :
    Valid W D (noLiveSet initial step) ↔
      ¬ ∃ A, D A ∧ (∃ n x, W initial n x ∧ A x) ∧
        ∀ x, A x → ∃ y, W step x y ∧ A y := by
  constructor
  · intro h
    exact (real_noLiveSet initial step).mp
      (h (fun _ => Classical.arbitrary N) (fun _ => U) (fun _ => hu))
  · intro h _ _ _
    exact (real_noLiveSet initial step).mpr h

section Arithmetic
variable [LinearOrder N] [Zero N]

theorem noLiveSet_iff (M : Model N) (initial step : Nat) (bin : Bin M (W step)) :
    Valid W M.set (noLiveSet initial step) ↔
      ¬ ∃ n f, Fn M f ∧ W initial n (f 0) ∧ ∀ i, W step (f i) (f (M.S i)) := by
  rw [valid_noLiveSet (M.idFn.eq M.idFn) initial step]
  apply not_congr
  constructor
  · rintro ⟨A,hA,⟨n,x,start,hx⟩,live⟩
    obtain ⟨g,hg,eq,_,advance⟩ := M.orbit hA bin live hx
    exact ⟨n,g,hg,eq.symm ▸ start,advance⟩
  · rintro ⟨n,f,hf,start,advance⟩
    have rangeAd : Ad M (fun x => ∃ i, f i = x) :=
      M.ex (p := fun x i => f i = x) (fun hx hi => (hf.comp hi).eq hx)
    refine ⟨_,rangeAd,⟨n,f 0,start,0,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨f (M.S i),advance i,M.S i,rfl⟩

theorem geometric_run (A : DefArithmetic W P) (s : Nat) :
    Valid W (Definable W P) (geometric s) ↔ Geometric A s :=
  noLiveSet_iff A.model _ _ (A.bin (Definable₂.rel W P _))

theorem geometric_iff_of_arithmetic (h : Transfer standard W P) (A : DefArithmetic W P)
    (less : W lessIndex = (· < ·)) (n : Nat) :
    Valid W (Definable W P) (geometric (n+1)) ↔
      Induct (Definable W P) (W (indexOf (Calibration.geom n).index)) :=
  (geometric_run A (n+1)).trans (h.geom_indexed A less n)

end Arithmetic

theorem geometric_iff [Nonempty N] (h : Transfer standard W P)
    (ti : Induct (Definable W P) (W lessIndex)) (n : Nat) :
    Valid W (Definable W P) (geometric (n+1)) ↔
      Induct (Definable W P) (W (indexOf (Calibration.geom n).index)) := by
  obtain ⟨lo,z,less,⟨A⟩⟩ := h.arithmetic standard_less ti
  exact geometric_iff_of_arithmetic h A less n

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.geometric_closed
#print axioms OneY.PairPTO.ACA.Second.geometric_iff

