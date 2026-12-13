import OneYTruth.OmegaPTO.Bounds

/-! Finitary proof-theoretic reduction. The two comparisons and the
interpretation of the particular scheme are explicit hypotheses. -/
namespace OmegaY.PTO
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal Expansion.Dynamics

def flatten {S : Type} (H : Nat → Nat → S) (n : Nat) : S :=
  H n.unpair.1 n.unpair.2

theorem flatten_eq {S : Type} (H : Nat → Nat → S) :
    Set.range (flatten H) = ⋃ k, Set.range (H k) := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact Set.mem_iUnion.mpr ⟨n.unpair.1,n.unpair.2,rfl⟩
  · intro h
    obtain ⟨k,i,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨Nat.pair k i,by simp [flatten]⟩

structure Interpretation (H : Nat → Formula) (C : Nat → Presentation) : Prop where
  sat : Realized H C
  primitive : ∀ i, NoSearch (C i).index
  derives : ∀ i, Proven arithmeticTruth (Set.range H) (C i)

namespace Interpretation
variable {H : Nat → Formula} {C : Nat → Presentation} {a : Ordinal.{0}}

theorem of_union {J : Nat → Nat → Formula} {A : Nat → Nat → Presentation}
    (h : ∀ k, Interpretation (J k) (A k)) :
    Interpretation (flatten J) (flatten A) where
  sat M i r := (h i.unpair.1).sat M i.unpair.2 r
  primitive i := (h i.unpair.1).primitive i.unpair.2
  derives i := by
    apply Derives.mono ((h i.unpair.1).derives i.unpair.2)
    rw [flatten_eq]
    exact Set.subset_iUnion (fun k => Set.range (J k)) _

theorem exact_of_bounds (I : Interpretation H C)
    (above : ∀ c, (∀ i, (C i).otp ≤ c) → a ≤ c)
    (below : ∀ i, epsilonAbove (C i).otp ≤ a) :
    woPTO aca₀ (Set.range H) = a ∧ woPTO strongBase (Set.range H) = a := by
  have high := scheme_bound pa_correct I.sat below
  have low (i : Nat) := strong_cofinal (I.primitive i) (I.derives i)
  obtain ⟨T,_,d,_⟩ := low 0
  constructor
  · have lub : IsLUB (spectrum aca₀ (Set.range H)) a := by
      refine ⟨high,fun b h => above b fun i => ?_⟩
      obtain ⟨U,_,p,e⟩ := low i
      exact e.trans (h ⟨U,strong_sub p,rfl⟩)
    exact lub.csSup_eq ⟨_,T,strong_sub d,rfl⟩
  · have lub : IsLUB (spectrum strongBase (Set.range H)) a := by
      constructor
      · rintro _ ⟨U,p,rfl⟩
        exact high ⟨U,strong_sub p,rfl⟩
      · intro b h
        apply above b
        intro i
        obtain ⟨U,_,p,e⟩ := low i
        exact e.trans (h ⟨U,p,rfl⟩)
    exact lub.csSup_eq ⟨_,T,d,rfl⟩

end Interpretation

structure Comparison (K : Nat) (C : Nat → Presentation) : Prop where
  cover : ∀ n, ∃ i, rho (child (root (K+1)) n) < (C i).otp
  simulation : ∀ i, ∃ E w N, Nonempty (Run (C i).lt E w) ∧
      Desc w.val (child (root (K+1)) N).val
  absorb : ∀ i, ∃ j, epsilonAbove (C i).otp ≤ (C j).otp

namespace Comparison
variable {K : Nat} {C : Nat → Presentation} {H : Nat → Formula}

theorem upper (a : Comparison K C) (i) : (C i).otp < b (K+1) := by
  obtain ⟨E,w,N,⟨d⟩,h⟩ := a.simulation i
  letI := (C i).wo
  exact d.below_seed h

theorem strict (a : Comparison K C) (i) : epsilonAbove (C i).otp < b (K+1) := by
  obtain ⟨j,h⟩ := a.absorb i
  exact h.trans_lt (a.upper j)

theorem lub (a : Comparison K C) :
    IsLUB (Set.range (fun i => (C i).otp)) (b (K+1)) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact (a.upper i).le
  · intro c h
    apply (first_cofinal (root (K+1)) (seed_nonempty _)).2
    rintro _ ⟨n,rfl⟩
    obtain ⟨i,t⟩ := a.cover n
    exact (Order.succ_le_iff.mpr t).trans (h ⟨i,rfl⟩)

theorem fixed (a : Comparison K C) (I : Interpretation H C) :
    woPTO aca₀ (Set.range H) = b (K+1) ∧ woPTO strongBase (Set.range H) = b (K+1) := by
  apply I.exact_of_bounds _ (fun i => (a.strict i).le)
  intro c h
  apply a.lub.2
  rintro _ ⟨i,rfl⟩
  exact h i

theorem external_union {J : Nat → Nat → Formula} {A : Nat → Nat → Presentation}
    (a : ∀ k, Comparison k (A k)) (I : ∀ k, Interpretation (J k) (A k)) :
    woPTO aca₀ (⋃ k, Set.range (J k)) = omegaType ∧
    woPTO strongBase (⋃ k, Set.range (J k)) = omegaType := by
  rw [← flatten_eq]
  apply (Interpretation.of_union I).exact_of_bounds
  · intro c h
    apply (seeds_cofinal 1).2
    rintro _ ⟨k,rfl⟩
    apply (a k).lub.2
    rintro _ ⟨i,rfl⟩
    simpa [flatten] using h (Nat.pair k i)
  · intro i
    exact (((a i.unpair.1).strict i.unpair.2).trans (rho_lt (root _))).le

end Comparison
end OmegaY.PTO
#print axioms OmegaY.PTO.Comparison.fixed
#print axioms OmegaY.PTO.Comparison.external_union
