import OneYTruth.WeakTR.PortPacketTables

/-! The bottom forest for complete triples and for their truncated prefixes. -/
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

noncomputable def parent (A : Numbers B) (i : ℕ) :=
  if i % 3 = 1 then zero A else slot A (i-1)

abbrev Edges (k : ℕ) (p : Obj A) := Codes 1 k (parent A) p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem parent_lt (A : Numbers B) {i : ℕ} (p : 1 ≤ i) :
    mem (parent A i) (slot A i) := by
  unfold parent
  split
  · exact (slot_lt A 0 i).mpr p
  exact (slot_lt _ _ _).mpr (by omega)

variable (ep : Edges k₀ p₀)
include ep

omit [Nonempty N] [Nonempty R] in
theorem Edges.preorder : Preorder (lookup p₀) (slot A k₀) := by
  refine ⟨⟨numeral_ord _ _,fun u v => Defined.arithmetic s ((Expr.const _ _).entry u v),
    ep.unique,?_⟩,?_⟩
  · intro i j _ h
    obtain ⟨_,p,_,rfl,rfl⟩ := ep.read.mp h
    exact parent_lt A p
  intro i j v _ h m n
  obtain ⟨t,p,b,rfl,rfl⟩ := ep.read.mp h
  obtain ⟨r,l,rfl⟩ := (below_slot _ _ _).mp m
  unfold parent at n ⊢
  split at n <;> rename_i cond
  · rw [if_pos cond]
    have u := (slot_lt A 0 r).mp n
    have q : 1 ≤ r := u
    exact ⟨_,ep.get q (by omega),(at_zero (member_ord (numeral_ord _ _) (parent_lt A q))).symm⟩
  have u := (slot_lt A (t-1) r).mp n
  omega

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Edges.rooted : Rooted (lookup p₀) (slot A k₀) := by
  intro i n h
  obtain ⟨t,u,rfl⟩ := (below_slot A k₀ _).mp n
  exact ⟨_,ep.get (show 1 ≤ t from Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h rfl)) u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Edges.trace (m : mem i (slot A k₀)) :
    Trace (lookup p₀) i (zero A) := by
  obtain ⟨t,u,rfl⟩ := (below_slot A k₀ _).mp m
  clear m
  induction t with
  | zero => exact .refl _ _
  | succ t ih =>
    have q := ep.get (Nat.succ_pos t) u
    refine (Trace.edge q).trans ?_
    unfold parent
    split
    · exact .refl _ _
    exact ih (by omega)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Edges.leaf {j : ℕ} (m : j % 3 = 0) (n : 0 < j) :
    Leaf (lookup p₀) (slot A k₀) (slot A j) := by
  intro i _ p
  obtain ⟨_,_,_,_,e⟩ := ep.read.mp p
  unfold parent at e
  split at e
  · have t := slot_inj (show slot A j = slot A 0 from e)
    omega
  have t := slot_inj e
  omega

#print axioms Edges.preorder

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
