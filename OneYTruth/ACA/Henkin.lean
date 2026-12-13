import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Monotone.Basic

/-! The Rasiowa–Sikorski construction with stronger conditions ordered below
weaker ones. The conditions need not themselves form a countable type. -/
namespace OneY.PairPTO.ACA

theorem meet_dense {P : Type} [Preorder P] {I : Type} [Countable I]
    (p : P) (D : I → P → Prop) (dense : ∀ i p, ∃ q ≤ p, D i q) :
    ∃ G : Set P, p ∈ G ∧ (∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, z ≤ x ∧ z ≤ y) ∧
      ∀ i, ∃ q ∈ G, D i q := by
  obtain ⟨schedule, hits⟩ := exists_surjective_nat (Option I)
  have step : ∀ (n : Nat) (x : P), ∃ y ≤ x, ∀ i, schedule n = some i → D i y := by
    intro n x
    cases schedule n with
    | none => exact ⟨x, le_rfl, fun i e => by cases e⟩
    | some j =>
      obtain ⟨y, l, h⟩ := dense j x
      exact ⟨y, l, fun i e => Option.some.inj e ▸ h⟩
  let chain : Nat → P := Nat.rec p (fun n x => (step n x).choose)
  have desc : Antitone chain :=
    antitone_nat_of_succ_le fun n => (step n (chain n)).choose_spec.1
  refine ⟨Set.range chain, ⟨0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨chain (max m n), ⟨max m n, rfl⟩, desc (le_max_left _ _), desc (le_max_right _ _)⟩
  · intro i
    obtain ⟨n, hn⟩ := hits (some i)
    exact ⟨chain (n+1), ⟨n+1, rfl⟩, (step n (chain n)).choose_spec.2 i hn⟩

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.meet_dense
