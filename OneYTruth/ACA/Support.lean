import OneYTruth.ACA.Collapse
import OneYTruth.ACA.Translate
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic

/-! Ground expansions may be indexed by infinite assignments. Only finitely
many coordinates are consulted in a finite sequent, and all instances of
first-order formulas can be enumerated using finite assignments. -/
namespace OneY.PairPTO.ACA

abbrev Env := Nat → Nat
abbrev Family := Env → Form

def Supported (A : Family) : Prop :=
  ∃ n : Nat, ∀ ρ σ : Env, (∀ i, i < n → ρ i = σ i) → A ρ = A σ

noncomputable def instances (V : Nat → Nat → Nat → Prop) (p : Fml) (ρ : Env) : Family :=
  fun σ => p.expand V (σ ∘ ρ)

def Seq (Γ : Set Family) (ρ : Env) : Set Form := (fun A => A ρ) '' Γ

private theorem image_bound (ρ : Env) (n : Nat) :
    ∃ k : Nat, ∀ i, i < n → ρ i < k := by
  induction n with
  | zero => exact ⟨0, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (ρ n + 1), fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (hk i h).trans_le (le_max_left _ _)
    · exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

theorem instances_supported (V : Nat → Nat → Nat → Prop) (p : Fml) (ρ : Env) :
    Supported (instances V p ρ) := by
  obtain ⟨k, hk⟩ := image_bound ρ p.bound
  exact ⟨k, fun σ τ h => p.expand_agree V fun i hi => h (ρ i) (hk i hi)⟩

theorem instances_countable (V : Nat → Nat → Nat → Prop) :
    Set.Countable {A | ∃ p ρ, instances V p ρ = A} := by
  let f : (Σ p : Fml, Fin p.bound → Nat) → Family :=
    fun a => instances V a.1 fun i => if h : i < a.1.bound then a.2 ⟨i, h⟩ else 0
  apply (Set.countable_range f).mono
  rintro _ ⟨p, ρ, rfl⟩
  refine ⟨⟨p, fun i => ρ i.val⟩, ?_⟩
  funext σ
  apply p.expand_agree V
  intro i hi
  simp only [Function.comp_apply, dif_pos hi]

theorem uniform_support {Γ : Set Family} (fin : Γ.Finite) (s : ∀ A ∈ Γ, Supported A) :
    ∃ n : Nat, ∀ ρ σ : Env, (∀ i, i < n → ρ i = σ i) → ∀ A ∈ Γ, A ρ = A σ := by
  induction Γ, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ h => h.elim⟩
  | @insert A Γ _ _ ih =>
    obtain ⟨k, hk⟩ := s A (Set.mem_insert _ _)
    obtain ⟨m, hm⟩ := ih fun B b => s B (Set.mem_insert_of_mem _ b)
    refine ⟨max k m, fun ρ σ h B hb => ?_⟩
    rcases Set.mem_insert_iff.mp hb with rfl | b
    · exact hk ρ σ fun i t => h i (t.trans_le (le_max_left _ _))
    · exact hm ρ σ (fun i t => h i (t.trans_le (le_max_right _ _))) B b

theorem seq_supported {Γ : Set Family} (fin : Γ.Finite) (s : ∀ A ∈ Γ, Supported A) :
    ∃ n : Nat, ∀ ρ σ : Env, (∀ i, i < n → ρ i = σ i) → Seq Γ ρ = Seq Γ σ := by
  obtain ⟨n, hn⟩ := uniform_support fin s
  exact ⟨n, fun ρ σ h => Set.image_congr fun A ha => hn ρ σ h A ha⟩

end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.instances_countable
#print axioms OneY.PairPTO.ACA.seq_supported
