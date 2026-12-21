import OneYTruth.WeakTR.PortPacketSleeping

/-! §4.1. An unstarted prefix records the actual parent and the three empty marks. -/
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

variable {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Obj A}

def Trio (p l r a i j k : Obj A) :=
  Register.Later a i ∧ Register.Later i j ∧ Register.Later j k ∧
  lookup p i r ∧ lookup p j i ∧ lookup p k j ∧
  lookup l i (pair (chipF A) (zero A)) ∧ lookup l j (pair (chipG A) (zero A)) ∧
  lookup l k (pair (exitT A) (zero A))

def Nap (p l r : Obj A) : ℕ → Obj A → Prop
  | 0, z => z = r
  | n+1, z => ∃ a i j, Nap p l r n a ∧ Trio p l r a i j z

def Shield (d p r z : Obj A) :=
  ∀ i j, mem i d → mem z i → lookup p i j → ¬ Span r z j

def Sleeping (d p l r : Obj A) (n : ℕ) (z : Obj A) :=
  mem z d ∧ Nap p l r n z ∧ Shield d p r z

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Nap.start (p : Nap p₀ l₀ r k₀ z) (o : IsOrd z) : Le r z := by
  induction k₀ generalizing z with
  | zero => exact .inr (Eq.symm p)
  | succ n ih =>
    obtain ⟨_,_,_,u,a,b,c,_⟩ := p
    have m := o.1 _ c.1 _ b.1
    have t := o.1 _ m _ a.1
    exact .inl ((ih u (member_ord o t)).up o t)

theorem Nap.room (p : Nap p₀ l₀ r k₀ z) (o : IsOrd z) (n : k₀ ≠ 0) : mem r z := by
  cases k₀ with
  | zero => exact (n rfl).elim
  | succ k =>
    obtain ⟨_,_,_,u,a,b,c,_⟩ := p
    have t := o.1 _ (o.1 _ c.1 _ b.1) _ a.1
    exact (u.start (member_ord o t)).up o t

theorem Nap.item (p : Nap p₀ l₀ r k₀ z) (o : IsOrd z) (q : Span r z v) :
    ∃ a i j k, Trio p₀ l₀ r a i j k ∧ Le r a ∧ Le k z ∧ (v = i ∨ v = j ∨ v = k) := by
  induction k₀ generalizing z with
  | zero =>
    have eq : z = r := p
    exact (opposite o q.2 (eq.symm ▸ q.1)).elim
  | succ n ih =>
    obtain ⟨a,i,j,u,b⟩ := p
    have m := o.1 _ b.2.2.1.1 _ b.2.1.1
    have t := o.1 _ m _ b.1.1
    have l := u.start (member_ord o t)
    by_cases h : v = i ∨ v = j ∨ v = z
    · exact ⟨_,_,_,_,b,l,.inr rfl,h⟩
    have ev := q.2.resolve_right (fun e => h (.inr (.inr e)))
    have ej := (b.2.2.1.2 _ ev).resolve_right (fun e => h (.inr (.inl e)))
    have ei := (b.2.1.2 _ ej).resolve_right (fun e => h (.inl e))
    obtain ⟨_,_,_,_,y,s,g,r'⟩ := ih u (member_ord o t) ⟨q.1,b.1.2 _ ei⟩
    exact ⟨_,_,_,_,y,s,.inl (g.up o t),r'⟩

theorem Nap.empty (p : Nap p₀ l₀ r k₀ z) (o : IsOrd z) (q : Span r z v) :
    MarkAt l₀ v (zero A) ∧ (Chip l₀ v ∨ Kind l₀ v (exitT A)) := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,a,b,c⟩,_,_,h⟩ := p.item o q
  rcases h with rfl|rfl|rfl
  · exact ⟨⟨_,a⟩,.inl (.inl ⟨_,a⟩)⟩
  · exact ⟨⟨_,b⟩,.inl (.inr ⟨_,b⟩)⟩
  exact ⟨⟨_,c⟩,.inr ⟨_,c⟩⟩
end

#print axioms Nap.item

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
