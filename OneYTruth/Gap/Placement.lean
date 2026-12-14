import OneYTruth.Gap.History
import OneYTruth.Gap.Clock

/-!
# From a local certificate check to coverage (§9.2)

The only induction instance on the index order in 'coverage' concerns the
first missing internal certificate. The index order can be ill-founded
externally. Constructing and checking codes in the object model are separate
obligations, exposed by the interface below.
-/
namespace OmegaY.PTO.Gap.History
open Ordinal
open scoped Ordinal

universe u v w x y
variable {I : Type u} [LinearOrder I] {C : Type v} {X : Type w} {V : Type x} {S : Type y}

structure Search (F : Rules I X V S) (D : Coding C I X V S) where
  pool : I → Set C
  budget : I → Set C
  test : I → C → Prop
  old : ∀ {i j}, i < j → budget i ⊆ pool j
  absolute : ∀ j, ∀ c ∈ pool j, D.last c < j →
    (test j c ↔ Pass F (fun i => i ≤ D.last c) (D.read c))
  least : ∀ j, ∀ c ∈ pool j, D.last c < j → test j c →
    ∀ d ∈ pool j, D.last d < j → test j d → FirstDiff (D.read c) (D.read d)
  form : ∀ (j : I) (H : Graph I X V S),
    H = D.scan (pool j) j (test j) → Pass F (fun i => i < j) H →
    ∃ v t, F.valuations j {x | F.member H j x} v ∧
      F.satisfaction j {x | F.member H j x} v t
  pack : ∀ (j : I) (r : Row X V S),
    Pass F (fun i => i ≤ j) (put (D.scan (pool j) j (test j)) j r) →
    ∃ c ∈ budget j, D.last c = j ∧ D.read c = put (D.scan (pool j) j (test j)) j r

namespace Search
variable {F : Rules I X V S} {D : Coding C I X V S} (s : Search F D)

def present (i : I) : Prop :=
  ∃ c ∈ s.budget i, D.last c = i ∧ Pass F (fun j => j ≤ i) (D.read c)

theorem progress (j : I) (earlier : ∀ i, i < j → s.present i) : s.present j := by
  have sup : D.Supply F (s.pool j) j := by
    apply Coding.supply_of_exact
    intro i l
    obtain ⟨c,m,e,t⟩ := earlier i l
    exact ⟨c,s.old l m,e,e.symm ▸ t⟩
  have min : D.LocalMin F (s.pool j) j := by
    rintro c d ⟨pc,hc,kc⟩ ⟨pd,hd,kd⟩
    exact s.least j c pc hc ((s.absolute j c pc hc).mpr kc)
      d pd hd ((s.absolute j d pd hd).mpr kd)
  have eq : D.scan (s.pool j) j (s.test j) = D.join F (s.pool j) j := by
    funext i r
    exact propext (Coding.scan_iff (s.absolute j))
  have formed := s.form j _ eq.symm (Coding.join_pass min sup)
  obtain ⟨r,h⟩ := Coding.join_extend min sup formed
  rw [← eq] at h
  obtain ⟨c,mc,l,a⟩ := s.pack j r h
  exact ⟨c,mc,l,a.symm ▸ h⟩

/-- Only this particular bounded failure predicate needs a least point. -/
theorem coverage (leastMissing : (∃ j, ¬ s.present j) →
    ∃ j, ¬ s.present j ∧ ∀ i, i < j → s.present i) :
    ∀ j, s.present j := by
  intro j
  by_contra missing
  obtain ⟨i,bad,prev⟩ := leastMissing ⟨j,missing⟩
  exact bad (s.progress i prev)

end Search

/-- For ordinary ordinals the early budget and the later search pool
are nested, even at the first successor and at limits. -/
theorem budget_in_pool (layer : Ordinal.{u} → Set C) (mono : Monotone layer)
    {i j : Ordinal.{u}} (l : i < j) :
    layer (ω ^ (2 : ℕ) * (i + 1)) ⊆ layer (ω ^ (2 : ℕ) * j + ω * 2) := by
  have ij : i + 1 ≤ j := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_iff.mpr l
  exact mono ((mul_le_mul_right ij _).trans le_self_add)

#print axioms Search.progress
#print axioms Search.coverage
#print axioms budget_in_pool
end OmegaY.PTO.Gap.History
