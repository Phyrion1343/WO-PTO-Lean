import OneYTruth.WeakTR.SumCodes

/-! The sum is well ordered internally, including empty summands. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {I J : Index B} {f g : N → N} {D L : R}
  (eq : ∀ i j, B.eqN i j ↔ i = j)

theorem dom_left (I J : Index B) (a : Injective f) (e : ∀ i j, f i ≠ g j) (i) :
    Domain I J f g (f i) ↔ I.inDom i := by
  simp [Domain,a.eq_iff,show ∀ j, g j ≠ f i from fun j => (e i j).symm]

theorem dom_right (I J : Index B) (b : Injective g) (e : ∀ i j, f i ≠ g j) (i) :
    Domain I J f g (g i) ↔ J.inDom i := by simp [Domain,b.eq_iff,e]

theorem rel_left (I J : Index B) (a : Injective f) (e : ∀ i j, f i ≠ g j) (i j) :
    Rel I J f g (f i) (f j) ↔ I.lt i j := by
  simp [Rel,a.eq_iff,show ∀ i j, g j ≠ f i from fun i j => (e i j).symm]

theorem rel_right (I J : Index B) (b : Injective g) (e : ∀ i j, f i ≠ g j) (i j) :
    Rel I J f g (g i) (g j) ↔ J.lt i j := by simp [Rel,b.eq_iff,e]

theorem cross (I J : Index B) (f g : N → N) (i j) : Rel I J f g (f i) (g j) :=
  .inr (.inr ⟨i,j,rfl,rfl⟩)

theorem back (I J : Index B) (e : ∀ i j, f i ≠ g j) (i j) :
    ¬Rel I J f g (g i) (f j) := by
  simp [Rel,e,show ∀ i j, g j ≠ f i from fun i j => (e i j).symm]

include eq in
theorem linear (a : Injective f) (b : Injective g) (e : ∀ i j, f i ≠ g j)
    (u : ∀ k, B.mem k D ↔ Domain I J f g k)
    (l : ∀ k t, before B L k t ↔ Rel I J f g k t) :
    InternalLinear B D L := by
  have q := rel_left I J a e
  have r := rel_right I J b e
  have w := cross I J f g
  have z := back I J e
  intro i m
  rcases (u i).mp m with (⟨i,d,rfl⟩|⟨i,d,rfl⟩)
  · refine ⟨by rw [l,q]; exact I.ir d,fun j h => ?_⟩
    rcases (u j).mp h with (⟨j,x,rfl⟩|⟨j,x,rfl⟩)
    · refine ⟨by rw [l,l,q,q,eq,a.eq_iff,← eq]; exact I.cmp d x,fun k y => ?_⟩
      rcases (u k).mp y with (⟨k,y₁,rfl⟩|⟨k,y₁,rfl⟩)
      · rw [l,l,l,q,q,q]
        exact I.tr d x y₁
      exact fun _ _ => (l _ _).mpr (w _ _)
    refine ⟨.inr (.inl ((l _ _).mpr (w _ _))),fun k y _ v => ?_⟩
    rcases (u k).mp y with (⟨k,y₁,rfl⟩|⟨k,y₁,rfl⟩)
    · exact (z _ _ ((l _ _).mp v)).elim
    exact (l _ _).mpr (w _ _)
  refine ⟨by rw [l,r]; exact J.ir d,fun j h => ?_⟩
  rcases (u j).mp h with (⟨j,x,rfl⟩|⟨j,x,rfl⟩)
  · exact ⟨.inr (.inr ((l _ _).mpr (w _ _))),fun _ _ v => (z _ _ ((l _ _).mp v)).elim⟩
  refine ⟨by rw [l,l,r,r,eq,b.eq_iff,← eq]; exact J.cmp d x,fun k y => ?_⟩
  rcases (u k).mp y with (⟨k,y₁,rfl⟩|⟨k,y₁,rfl⟩)
  · exact fun _ v => (z _ _ ((l _ _).mp v)).elim
  rw [l,l,l,r,r,r]
  exact J.tr d x y₁

theorem founded_sum (a : Injective f) (b : Injective g) (e : ∀ i j, f i ≠ g j)
    (u : ∀ k, B.mem k D ↔ Domain I J f g k)
    (l : ∀ k t, before B L k t ↔ Rel I J f g k t)
    (p : ∀ T : R, B.sets (fun i => B.mem (f i) T))
    (q : ∀ T : R, B.sets (fun i => B.mem (g i) T)) : InternalWF B D L := by
  rintro T ⟨k,d,v⟩
  by_cases h : ∃ i, I.inDom i ∧ B.mem (f i) T
  · obtain ⟨i,x,r,y⟩ := minimum I.wo.2 (p T) h
    refine ⟨_,(u _).mpr (.inl ⟨i,x,rfl⟩),r,fun j m n t => ?_⟩
    rcases (u _).mp m with (⟨j,s,rfl⟩|⟨j,s,rfl⟩)
    · exact y j s ((rel_left _ _ a e _ _).mp ((l _ _).mp t)) n
    exact back I J e _ _ ((l _ _).mp t)
  have w : ∃ i, J.inDom i ∧ B.mem (g i) T := by
    rcases (u _).mp d with (⟨i,s,rfl⟩|⟨i,s,rfl⟩)
    · exact (h ⟨_,s,v⟩).elim
    exact ⟨_,s,v⟩
  obtain ⟨i,x,r,y⟩ := minimum J.wo.2 (q T) w
  refine ⟨_,(u _).mpr (.inr ⟨i,x,rfl⟩),r,fun j m n t => ?_⟩
  rcases (u _).mp m with (⟨j,s,rfl⟩|⟨j,s,rfl⟩)
  · exact h ⟨_,s,n⟩
  exact y j s ((rel_right _ _ b e _ _).mp ((l _ _).mp t)) n

include eq in
theorem sum (I J : Index B) (A : Numbers B) :
    ∃ K : Index B, Sums I J K (Tag A A.raw.zero) (Tag A (A.raw.S A.raw.zero)) := by
  let c := A.raw.zero
  let d := A.raw.S c
  obtain ⟨D,L,u,l⟩ := makeCodes A I J c d
  have a := Tag.inj A c
  have b := Tag.inj A d
  have e := Tag.disjoint A (A.succ_ne c).symm
  exact ⟨⟨D,L,linear eq a b e u l,
    founded_sum a b e u l (Tag.pull A c) (Tag.pull A d)⟩,
    fun i => (u _).trans (dom_left _ _ a e i),fun i => (u _).trans (dom_right _ _ b e i),
    fun i j => (l _ _).trans (rel_left _ _ a e i j),
    fun i j => (l _ _).trans (rel_right _ _ b e i j),
    fun i j => (l _ _).mpr (cross I J _ _ i j),fun i => (u i).mp⟩

#print axioms sum
end Flat

end OneY.WeakTR.Source
