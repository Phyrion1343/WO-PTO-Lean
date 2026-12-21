import OneYTruth.WeakTR.PortPacketCapacity

/-! Recover the whole canonical prefix when the root is ready to wake. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Nap.locate (h : Nap p₀ l₀ (zero A) k₀ z) (o : IsOrd z) :
    z = slot A (3*k₀) ∧ ∀ i, 0 < i → i ≤ 3*k₀ →
      lookup p₀ (slot A i) (Packets.parent A i) ∧ lookup l₀ (slot A i) (data A i) := by
  induction k₀ generalizing z with
  | zero =>
    exact ⟨h,fun i p q => by omega⟩
  | succ n ih =>
    obtain ⟨a,i,j,u,ab,bc,ci,p,q,r,f₀,g₀,t₀⟩ := h
    have oj := member_ord o ci.1
    have oi := member_ord oj bc.1
    obtain ⟨rfl,old⟩ := ih u (member_ord oi ab.1)
    obtain rfl := later_same ab (slot_next A (3*n)) oi (numeral_ord _ _)
    obtain rfl := later_same bc (slot_next A (3*n+1)) oj (numeral_ord _ _)
    obtain rfl := later_same ci (slot_next A (3*n+2)) o (numeral_ord _ _)
    rw [Nat.mul_succ]
    refine ⟨rfl,?_⟩
    intro i a b
    by_cases t : i ≤ 3*n
    · exact old i a t
    have k : i = 3*n+1 ∨ i = 3*n+2 ∨ i = 3*n+3 := by omega
    rcases k with rfl|rfl|rfl
    · simp only [Packets.parent,data,role,if_neg (show 3*n+1 ≠ 0 by omega),
        if_pos (show (3*n+1) % 3 = 1 by omega)]
      exact ⟨p,f₀⟩
    · simp only [Packets.parent,data,role,if_neg (show 3*n+2 ≠ 0 by omega),
        if_neg (show (3*n+2) % 3 ≠ 1 by omega),if_pos (show (3*n+2) % 3 = 2 by omega)]
      exact ⟨q,g₀⟩
    simp only [Packets.parent,data,role,if_neg (show 3*n+3 ≠ 0 by omega),
      if_neg (show (3*n+3) % 3 ≠ 1 by omega),if_neg (show (3*n+3) % 3 ≠ 2 by omega)]
    exact ⟨r,t₀⟩

theorem Nap.parents (h : Nap p₀ l₀ (zero A) k₀ z) (l : Register.Later z d)
    (src : Frame d p₀ f l₀) : Edges (length k₀) p₀ := by
  obtain ⟨rfl,old⟩ := h.locate (member_ord src.tree.ord l.1)
  have eq := later_same l (slot_next A _) src.tree.ord (numeral_ord _ _)
  change d = slot A (length k₀) at eq
  subst d
  intro v
  constructor
  · intro p
    obtain ⟨_,_,rfl,m,t⟩ := (src.edges _).mp p
    obtain ⟨i,n,rfl⟩ := (below_slot _ _ _).mp m
    have ne : 1 ≤ i := by
      by_contra e
      obtain rfl : i = 0 := by omega
      exact SetTree.zero _ _ (src.tree.back m t)
    obtain rfl := src.tree.single t (old _ ne (Nat.le_of_lt_succ n)).1
    exact ⟨i,ne,n,rfl⟩
  rintro ⟨_,p,n,rfl⟩
  exact SetTree.entry_iff.mp (old _ p (Nat.le_of_lt_succ n)).1
end

#print axioms Nap.parents

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
