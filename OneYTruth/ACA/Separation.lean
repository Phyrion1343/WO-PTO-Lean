import OneYTruth.ACA.Principles
import OneYTruth.ACA.Enumeration
import OneYTruth.ACA.GeoArithmetic

/-! A simultaneous separation theorem for every relation named by a
program. All small source orders use the same model and the same
predicate. The bound is external, not an axiom of the model. -/
namespace OneY.PairPTO.ACA
open Ordinal Calibration
open scoped Ordinal

def Induct {N : Type} (D : (N → Prop) → Prop) (L : N → N → Prop) :=
  ∀ p, D p → (∀ x, (∀ y, L y x → p y) → p x) → ∀ x, p x

def Ranked (e : Ord) (L : Rel) :=
  ∃ f : Nat → Ord, (∀ ⦃x y⦄, L x y → f x < f y) ∧ ∀ x, f x < e

theorem natural_ranked {e : Ord} (h : ω ≤ e) : Ranked e (standard lessIndex) := by
  rw [standard_less]
  exact ⟨Nat.cast, fun _ _ t => Nat.cast_lt.mpr t,fun i => (natCast_lt_omega0 i).trans_le h⟩

theorem standard_order (A : Presentation) : standard (indexOf A.index) = A.lt :=
  (standard_index _).trans (program_eq _)

theorem presented_ranked {e : Ord} (A : Presentation) (h : A.otp ≤ e) :
    Ranked e (standard (indexOf A.index)) := by
  rw [standard_order]
  letI := A.wo
  exact ⟨typein A.lt,fun _ _ t => (typein_lt_typein _).mpr t,fun i =>
    (typein_lt_type A.lt i).trans_le h⟩

/-- A countable countermodel with all arithmetically definable subsets
relative to the failed induction predicate. -/
structure Separation (e : Ord) (target : Nat) where
  N : Type
  inhabited : Nonempty N
  W : Nat → N → N → Prop
  P : N → Prop
  sound : Transfer standard W P
  small : ∀ i, Ranked e (standard i) → Induct (Definable W P) (W i)
  fails : ¬ Induct (Definable W P) (W target)
  count : Countable N

theorem separate {e : Ord} (T : Presentation) (big : epsilonAbove e < T.otp) :
    Nonempty (Separation e (indexOf T.index)) := by
  letI := T.wo
  obtain ⟨g⟩ := generic (R := T.lt) standard big
  letI : Nonempty g.model.Dom := ⟨g.model.quo 0⟩
  refine ⟨g.model.Dom, inferInstance, g.model.relQ, g.model.predQ,
    ⟨standard_names,g.arithmetic⟩, ?_, ?_,Function.Surjective.countable g.model.quo_surjective⟩
  · rintro i ⟨f,step,low⟩ p ⟨t,ρ,x,h⟩ prog a
    apply (h a).mpr
    refine g.ti_of_rank i f (fun u => step u) low t ρ x ?_ a
    exact fun j l => (h j).mp (prog j fun k r => (h k).mpr (l k r))
  · obtain ⟨pr,no⟩ := g.target _ (standard_order T)
    exact fun all => no (all _ (Definable.predicate _ _) pr)

theorem Separation.arithmetic {e : Ord} {i : Nat} (M : Separation e i) (w : ω ≤ e) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N),
      M.W lessIndex = (· < ·) ∧ Nonempty (DefArithmetic M.W M.P) := by
  letI := M.inhabited
  exact M.sound.arithmetic standard_less (M.small _ (natural_ranked w))

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.separate
#print axioms OneY.PairPTO.ACA.Separation.arithmetic
