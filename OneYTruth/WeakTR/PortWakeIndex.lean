import OneYTruth.WeakTR.PortWakeOffsets

/-! §6.3. Recover a sleeping suffix from its genuine f, g, t edges at any column. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Nap.indexed (p : Nap p₀ l₀ x k₀ z) (o : IsOrd z)
    (sc : SumScale x (slot A m'₀) g e) (len : 3*k₀ < m'₀) :
    Offset g (slot A (3*k₀)) z ∧
    ∀ j, 0 < j → j ≤ 3*k₀ →
      ∃ v y, Offset g (slot A j) v ∧ Offset g (Packets.parent A j) y ∧
      lookup p₀ v y ∧ lookup l₀ v (data A j) := by
  induction k₀ generalizing z with
  | zero =>
    have eq : z = x := p
    subst z
    exact ⟨sc.first ((slot_lt A 0 m'₀).mpr (by omega)),fun _ a b => by omega⟩
  | succ n ih =>
    obtain ⟨a,i,j,u,ab,bc,ci,p,q,r,f₀,g₀,t₀⟩ := p
    have oj := member_ord o ci.1
    have oi := member_ord oj bc.1
    obtain ⟨ha,old⟩ := ih u (member_ord oi ab.1) (by omega)
    have hi := offset_step sc ha (by omega) oi ab
    have hj := offset_step sc hi (by omega) oj bc
    have hz := offset_step sc hj (by omega) o ci
    rw [Nat.mul_succ]
    refine ⟨hz,?_⟩
    intro v b c
    by_cases t : v ≤ 3*n
    · exact old v b t
    have k : v = 3*n+1 ∨ v = 3*n+2 ∨ v = 3*n+3 := by omega
    rcases k with rfl|rfl|rfl
    · simp only [Packets.parent,data,role,if_neg (show 3*n+1 ≠ 0 by omega),
        if_pos (show (3*n+1) % 3 = 1 by omega)]
      exact ⟨_,_,hi,sc.first ((slot_lt A 0 m'₀).mpr (by omega)),p,f₀⟩
    · simp only [Packets.parent,data,role,if_neg (show 3*n+2 ≠ 0 by omega),
        if_neg (show (3*n+2) % 3 ≠ 1 by omega),if_pos (show (3*n+2) % 3 = 2 by omega)]
      exact ⟨_,_,hj,hi,q,g₀⟩
    simp only [Packets.parent,data,role,if_neg (show 3*n+3 ≠ 0 by omega),
      if_neg (show (3*n+3) % 3 ≠ 1 by omega),if_neg (show (3*n+3) % 3 ≠ 2 by omega)]
    exact ⟨_,_,hz,hj,r,t₀⟩

theorem Nap.offset (p : Nap p₀ l₀ x k₀ z) (o : IsOrd d) (n : Register.Later z d) :
    ∃ g, SumScale x (slot A (length k₀)) g d := by
  have oz := member_ord o n.1
  obtain ⟨g,_,sc⟩ := sum_scale s ((p.start oz).ord oz)
    (show IsOrd (slot A (length k₀)) from numeral_ord _ _)
  have top₀ := (p.indexed oz sc (Nat.lt_succ_self _)).1
  have end₀ := offset_last sc top₀ (slot_next A (3*k₀))
  obtain rfl := later_same end₀ n sc.ord o
  exact ⟨_,sc⟩

#print axioms Nap.indexed
#print axioms Nap.offset

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
