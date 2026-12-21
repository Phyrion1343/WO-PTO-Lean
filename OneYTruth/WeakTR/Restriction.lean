import OneYTruth.WeakTR.Uniqueness

/-! Compatibility on overlapping initial segments of real-coded orders. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable {D L D' L' : R} {c : Bool} {p q : N → R → O → Prop} {E F : O}
variable [Nonempty N]

/-- No external comparison of the order types is required. The test for
agreement along the graph must be representable in the number sort. -/
theorem compare_at (s : Model c B) (w : InternalWF B D L)
    (a : Solution B D L p E) (b : Solution B D' L' q F)
    (f : N → N) (onDomain : ∀ i, B.mem i D → B.mem (f i) D')
    (inc : ∀ i, B.mem i D → ∀ j, B.mem j D → before B L j i → before B L' (f j) (f i))
    (seen : Defined B (one N R O) (fun i => ∀ X, atStage B E i X ↔ atStage B F (f i) X))
    (step : ∀ i, B.mem i D → ∀ H G, Earlier B D L E i H →
      Earlier B D' L' F (f i) G →
      (∀ j, B.mem j D → before B L j i → ∀ Y, atStage B H j Y ↔ atStage B G (f j) Y) →
      ∀ X, p i X H ↔ q (f i) X G) :
    ∀ i, B.mem i D → ∀ X, atStage B E i X ↔ atStage B F (f i) X := by
  apply induction s w seen
  intro i m ih
  obtain ⟨H,u,r⟩ := a i
  obtain ⟨G,v,t⟩ := b (f i)
  have e := step i m H G u v fun j d l Y => by
    rw [u,v]
    simp only [d,l,true_and,onDomain j d,inc i m j d l,ih j d l Y]
  intro X
  rw [r,t,e]
  simp [m,onDomain i m]

/-- A literal initial segment in a shared coordinate system. Covers
different ambient domains and different relation codes. -/
def Initial (B : Structure N R O) (D L D' L' : R) : Prop :=
  (∀ i, B.mem i D → B.mem i D') ∧ ∀ i, B.mem i D → ∀ j,
    (B.mem j D ∧ before B L j i ↔ B.mem j D' ∧ before B L' j i)

theorem restrict_eq [Nonempty R] (s : Model c B) (w : InternalWF B D L) (d : StepRule B p)
    (a : Solution B D L p E) (b : Solution B D' L' p F) (l : Initial B D L D' L') :
    ∀ i, B.mem i D → ∀ X, atStage B E i X ↔ atStage B F i X := by
  apply compare_at s w a b id l.1 (fun i m j d t => ((l.2 i m j).mp ⟨d,t⟩).2)
    (same_def E F)
  intro i m H G u v prev X
  apply d.ext
  intro j Y
  by_cases h : B.mem j D ∧ before B L j i
  · exact prev j h.1 h.2 Y
  rw [u,v]
  have n := mt (l.2 i m j).mpr h
  simp only [← and_assoc,h,n, false_and, id]

#print axioms restrict_eq

end OneY.WeakTR.Source
