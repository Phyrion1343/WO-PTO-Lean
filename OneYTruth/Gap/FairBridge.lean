import OneYTruth.Gap.Bounding
import OneYTruth.OmegaPTO

/-!
# From runs to the actual fair order (§§2, 6, 10)
The program construction and the interpretation of the object theories
are separate obligations. In particular no existence of runs is postulated.
-/
namespace OmegaY.PTO.Gap
open Ordinal

/-- Strengthening the table leaves the specific fair order unchanged. -/
theorem strong_fair (K r : ℕ) :
    ∃ (X : Type) (_ : LinearOrder X) (_ : WellFoundedLT X) (W : Bands K (r+1) X),
      Strong W ∧ typeLT X = type (Fair.Lt K r) ∧ typeLT X < b (K+1) := by
  let o := IsWellOrder.linearOrder (Fair.Lt K r)
  let d : @Fair.Naming K r Nat o := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  exact ⟨Nat, o, ⟨Fair.wellFounded K r⟩, @saturate K (r+1) Nat o d.witness,
    @saturated K (r+1) Nat o d.witness, rfl, fixed_fair_lt K r⟩

/-- States may include the entire history. An internal step preserves the last
answer. At a challenge every smaller answer must be available. -/
structure Run {A : Type} (P : A → A → Prop) (X : Type) [LinearOrder X] (S : Type) where
  atPoint : S → A → Prop
  rank : S → X
  first : ∀ x, ∃ s, atPoint s x
  move : ∀ s x, atPoint s x →
    (∃ t, atPoint t x ∧ rank t < rank s) ∨
    (∀ y, P y x → ∃ t, atPoint t y ∧ rank t < rank s)

variable {A : Type} {P : A → A → Prop} [IsWellOrder A P]

/-- Minimise over all reachable states at a given answer, including internal
states. The minimum cannot admit a further internal step. -/
theorem Run.bound {X S : Type} [LinearOrder X] [WellFoundedLT X]
    (run : Run P X S) : type P ≤ typeLT X := by
  let pool (x : A) : Set X := {z | ∃ s, run.atPoint s x ∧ run.rank s = z}
  have inhabited (x : A) : (pool x).Nonempty := by
    obtain ⟨s,h⟩ := run.first x
    exact ⟨_, s, h, rfl⟩
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  let score (x : A) : X := wf.min (pool x) (inhabited x)
  have dec : ∀ x y, P y x → score y < score x := by
    intro x y l
    obtain ⟨s,yes,eq⟩ := wf.min_mem (pool x) (inhabited x)
    change run.rank s = score x at eq
    rcases run.move s x yes with ⟨t,q,d⟩ | answer
    · have m : run.rank t ∈ pool x := ⟨t,q,rfl⟩
      exact (wf.not_lt_min (pool x) m (d.trans_eq eq)).elim
    · obtain ⟨t,q,d⟩ := answer y l
      have m : run.rank t ∈ pool y := ⟨t,q,rfl⟩
      exact (wf.min_le m).trans_lt (d.trans_eq eq)
  letI : LinearOrder A := IsWellOrder.linearOrder P
  have mono : StrictMono score := fun _ _ l => dec _ _ l
  exact type_le_iff'.mpr ⟨⟨⟨score,mono.injective⟩,mono.lt_iff_lt⟩⟩

/-- The program must work on each strong table at a fixed finite band count. -/
theorem of_program {K r : ℕ}
    (build : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] (W : Bands K (r+1) X),
      Strong W → ∃ S : Type, Nonempty (Run P X S)) :
    type P < b (K+1) := by
  obtain ⟨X,o,w,W,h,_,lt⟩ := strong_fair K r
  obtain ⟨_,⟨run⟩⟩ := @build X o w W h
  exact run.bound.trans_lt lt

/-- Index zero represents k=1. The two inequalities are explicit hypotheses. -/
theorem of_interleaving (g : ℕ → Ordinal.{0})
    (lo : ∀ n, b (n+2) < g n) (hi : ∀ n, g n ≤ b (n+3)) :
    StrictMono g ∧ (∀ n, g n < omegaType) ∧ IsLUB (Set.range g) omegaType := by
  have lt (n) := (hi n).trans_lt (rho_lt (root (n+3)))
  refine ⟨strictMono_nat_of_lt_succ (fun n => (hi n).trans_lt (lo (n+1))), lt, ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (lt n).le
  · intro c h
    apply (seeds_cofinal 2).2
    rintro _ ⟨n,rfl⟩
    exact (lo n).le.trans (h ⟨n,rfl⟩)

#print axioms strong_fair
#print axioms Run.bound
#print axioms of_program
#print axioms of_interleaving
end OmegaY.PTO.Gap
