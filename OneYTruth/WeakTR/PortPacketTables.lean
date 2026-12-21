import OneYTruth.WeakTR.PortFormalRoot
import OneYTruth.WeakTR.Numerals

/-! Finite tables for externally fixed numbers of sleeping groups. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

def Codes (m n : ℕ) (U : ℕ → Obj A) (f : Obj A) :=
  ∀ z, mem z f ↔ ∃ i : ℕ, m ≤ i ∧ i < n ∧ z = pair (slot A i) (U i)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem codes (m : ℕ) (U : ℕ → Obj A) (n : ℕ) : ∃ f, Codes m n U f := by
  induction n with
  | zero =>
    exact ⟨zero A,fun z => iff_of_false (SetTree.zero _ _)
      (fun ⟨_,_,l,_⟩ => Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    obtain ⟨f,t⟩ := ih
    by_cases h : m ≤ n
    · obtain ⟨g,u⟩ := SetTree.adjoin f (pair (slot A n) (U n))
      refine ⟨g,fun z => (u z).trans ?_⟩
      rw [t]
      constructor
      · rintro (⟨j,l,k,rfl⟩|rfl)
        · exact ⟨j,l,by omega,rfl⟩
        exact ⟨n,h,by omega,rfl⟩
      rintro ⟨j,l,k,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|b
      · exact .inr rfl
      exact .inl ⟨j,l,b,rfl⟩
    exact ⟨zero A,fun z => iff_of_false (SetTree.zero _ _) (fun ⟨_,_,_,_⟩ => by omega)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem slot_inj {i j : ℕ} (h : slot A i = slot A j) : i = j := by
  rcases lt_trichotomy i j with p|p|p
  · exact (SetTree.irrefl _ (h ▸ (slot_lt A i j).mpr p)).elim
  · exact p
  exact (SetTree.irrefl _ (h ▸ (slot_lt A j i).mpr p)).elim

variable (ct : Codes m'₀ k₀ U₀ f)
include ct

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Codes.read : lookup f i v ↔
    ∃ j, m'₀ ≤ j ∧ j < k₀ ∧ i = slot A j ∧ v = U₀ j := by
  rw [lookup,SetTree.entry_iff,ct]
  constructor
  · rintro ⟨_,l,u,h⟩
    obtain ⟨a,b⟩ := pair_split h
    exact ⟨_,l,u,a,b⟩
  rintro ⟨_,l,u,rfl,rfl⟩
  exact ⟨_,l,u,rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Codes.get {j : ℕ} (l : m'₀ ≤ j) (u : j < k₀) :
    lookup f (slot A j) (U₀ j) := ct.read.mpr ⟨_,l,u,rfl,rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Codes.unique : Single (lookup f) := by
  intro i x y u v
  obtain ⟨_,_,_,rfl,rfl⟩ := ct.read.mp u
  obtain ⟨_,_,_,e,rfl⟩ := ct.read.mp v
  obtain rfl := slot_inj e
  rfl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Codes.entries : Entries f (slot A k₀) := by
  intro z
  constructor
  · intro p
    obtain ⟨i,l,u,rfl⟩ := (ct z).mp p
    exact ⟨_,_,rfl,(slot_lt _ _ _).mpr u,ct.get l u⟩
  rintro ⟨_,_,rfl,_,u⟩
  exact SetTree.entry_iff.mp u

omit ct in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Codes.total (c : Codes 0 k₀ U₀ f) : Total f (slot A k₀) := by
  refine ⟨c.entries,?_⟩
  intro i m
  obtain ⟨j,l,rfl⟩ := (below_slot _ _ _).mp m
  exact ⟨_,c.get (Nat.zero_le _) l,fun _ r => c.unique r (c.get (Nat.zero_le _) l)⟩

#print axioms Codes.total

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
