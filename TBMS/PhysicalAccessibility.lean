import TBMS.CopyNative
import TBMS.LimitGeometry
import TBMS.PhysicalSeeds

/-! Transfer from the actual indexed expander to semantic descent. A fixed
bound works along a whole trajectory even as its finite partitions change. -/
namespace TBMS.Geometry

open TBMS.Native TBMS.Bands YesMetaZFC.BMS
open scoped Ordinal

noncomputable section

private theorem isOne_true {h : Expr} (e : isOne h = true) : h = one := by
  cases h with
  | nil => contradiction
  | snoc p c => cases p <;> cases c <;> first | rfl | contradiction

theorem physical_step {M : HeightModel} (adm : Admissible M) {x y : Expr}
    (typed : PhysicalDomain M x) (live : x ≠ .nil) {n : Nat} (step : fs x n = some y) :
    PhysicalDomain M y ∧ ∃ lower : heightBound M y ≤ heightBound M x,
    ∀ (Θ : Ordinal) (bound : heightBound M x ≤ Θ) (childLive : y ≠ .nil),
      TBMS.BandTransition (encode M y childLive Θ (lower.trans bound)) (encode M x live Θ bound) := by
  cases x with
  | nil => contradiction
  | snoc pre last =>
    cases last with
    | nil =>
      have eqn : pre = y := Option.some.inj step
      subst y
      refine ⟨typed.delete,(heightBound_snoc_zero M pre).symm.le,?_⟩
      intro Θ bound childLive
      exact deletion_transition M pre childLive Θ (by simpa using bound)
    | snoc c v h =>
      cases f : isOne h with
      | true =>
        obtain rfl := isOne_true f
        obtain ⟨ty,sub,ctx,square⟩ := physical_copy adm typed step
        refine ⟨ty,bound_of_endpoints_subset sub,?_⟩
        intro Θ bound childLive
        exact copy_transition Θ live childLive bound sub ty.admitted ty.regular.positive n ctx square
      | false =>
        have mem : c.snoc v h ∈ (pre.snoc (c.snoc v h)).columns := by simp [Expr.columns]
        obtain ⟨b,rfl,clip,_⟩ := actual_limit_child M adm pre c v h f (typed.admitted _ mem)
          (typed.regular.positive _ mem) n step
        exact ⟨⟨fs_regular _ typed.regular _ step,clip.newHeads pre typed.admitted,
          clip.units pre typed.admitted typed.regular.positive typed.unit⟩,clip.bound pre,
          fun Θ bound _ => clip.transition pre typed.admitted typed.regular.positive Θ bound⟩

theorem PhysicalDomain.descendant {M : HeightModel} (adm : Admissible M) {x r : Expr}
    (root : PhysicalDomain M r) (path : Relation.ReflTransGen FiniteStep x r) : PhysicalDomain M x := by
  induction path with
  | refl => exact root
  | tail _ edge ih =>
    obtain ⟨live,n,eqn⟩ := finiteStep_iff_fs.mp edge
    exact ih (physical_step adm root live eqn).1

/-- Every native trajectory from a unit diagram over an admissible height
system terminates, with independently chosen indices at every step. -/
theorem PhysicalDomain.accessible {M : HeightModel} (adm : Admissible M) {x : Expr}
    (typed : PhysicalDomain M x) : Acc FiniteStep x := by
  by_cases live : x = .nil
  · subst x
    exact finite_acc_iff.mpr (acc_zeros 0)
  let Θ := heightBound M x
  let represents (y : Expr) (A : TBMS.BandMatrix Θ) := PhysicalDomain M y ∧
    ∃ (yl : y ≠ .nil) (b : heightBound M y ≤ Θ), A = encode M y yl Θ b
  have countable : Θ < ω₁ := bound_lt_omega_one M adm x typed.admitted
  apply finite_acc_iff.mpr
  apply TBMS.nativeAcc_of_bandSimulation countable represents _ (A := encode M x live Θ le_rfl)
    (show represents x _ from ⟨typed,live,le_rfl,rfl⟩)
  rintro y _ ⟨hy,l,b,rfl⟩ _ n z edge
  by_cases terminal : z = .nil
  · exact .inl terminal
  obtain ⟨hz,lower,transition⟩ := physical_step adm hy l edge
  exact .inr ⟨_,⟨hz,terminal,lower.trans b,rfl⟩,transition Θ b terminal⟩

/-- This source has bad row exactly ω and is reached from the endpoint
through F₃. The conclusion covers all its descendants. -/
theorem omega_seed_all_trajectories :
    Standard (successorSeed (tower 1)) ∧
    wordHeight firstLimitModel (before (columnVerticals (successorSeedColumn (tower 1))) 1) = ω ∧
    Acc FiniteStep (successorSeed (tower 1)) :=
  ⟨successorSeed_omega_standard,(omega_row_expansion 0).1,
    (successorSeed_mem firstLimit_admissible (Or.inr rfl) (tower_regular 1)).accessible firstLimit_admissible⟩

end
end TBMS.Geometry
