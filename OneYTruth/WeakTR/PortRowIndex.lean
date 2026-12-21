import OneYTruth.WeakTR.PortFibers

/-! §6.1. Row correspondence on ordinary columns. The coordinates on foreign columns stay fixed. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

def Position (b homes tickets y i j : Obj A) :=
  (mem y homes ∧ Fiber b tickets y i j) ∨ (¬mem y homes ∧ j = i)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Position.local_iff (h : mem y homes) :
    Position b homes tickets y i j ↔ Fiber b tickets y i j :=
  ⟨fun p => (p.resolve_right (fun q => q.1 h)).2,fun p => .inl ⟨h,p⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Position.away (h : ¬mem y homes) :
    Position b homes tickets y i j ↔ j = i :=
  ⟨fun p => (p.resolve_left (fun q => h q.1)).2,fun p => .inr ⟨h,p⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Position.fixed (o : IsOrd b) (l : Le i b) :
    Position b homes tickets y i j ↔ j = i := by
  by_cases h : mem y homes
  · rw [Position.local_iff h]
    exact ⟨fun p => p.low o l,fun e => .inl ⟨l,e⟩⟩
  exact Position.away h

include src rows bill

theorem TicketRows.positions (n : mem y d) (r : Ordinary l₀ y) (path : Trace (Link f k) y x)
    (ob : IsOrd b) (o : IsOrd k) (l : Le i k) (t : HasPlace f i x)
    (p : Position b homes tickets y i j) : Position b homes tickets x i j := by
  by_cases low : Le i b
  · exact (Position.fixed ob low).mpr ((Position.fixed ob low).mp p)
  have m : ¬mem k b := fun h => low (.inl (l.up ob h))
  have eq := rows.stays s src n r m path
  rcases p with ⟨a,⟨q,_⟩|⟨g,u,v,w,z,t₀,t₁,q⟩⟩|⟨a,q⟩
  · exact (low q).elim
  · refine .inl ⟨eq.mp a,.inr ⟨g,_,_,_,z,?_,bill.align s src rows a path o l t t₁,q⟩⟩
    rcases t₀ with e|⟨b',_,h⟩
    · exact .inl e
    have ou := member_ord (l.ord o) z.1
    have p := Le.up (at_zero (member_ord ou b')).symm ou b'
    exact bill.align s src rows a path o (.inl (l.down o z.1)) (t.earlier src.words (.inl z.1) p)
      (.inr ⟨b',_,h⟩)
  exact .inr ⟨fun h => a (eq.mpr h),q⟩

omit rows in
theorem Position.strict (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (m : HasPlace f i y) (p : Position b homes tickets y i j)
    (q : Position b homes tickets y k v) (lt : mem k i) : mem v j := by
  by_cases hy : mem y homes
  · exact ((local_iff hy).mp p).strict s src bill.1 bank₀ next₀ hy m ((local_iff hy).mp q) lt
  rwa [(away hy).mp p,(away hy).mp q]

#print axioms TicketRows.positions
#print axioms Position.strict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
