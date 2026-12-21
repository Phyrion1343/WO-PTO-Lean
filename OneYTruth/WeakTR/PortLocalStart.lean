import OneYTruth.WeakTR.PortLocalWake

/-! The initial row invariants after the first t has disappeared. The sole ordinary column is the red root, with no high rows. -/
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

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀)
include cfg

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Remainder.root : lookup f (zero A) w :=
  cfg.words.get (Nat.zero_le 0) (by unfold tailSize; omega)

theorem Remainder.normal : Kind l₀ (zero A) (normal A) :=
  ⟨_,cfg.marks.get (Nat.zero_le 0) (by unfold tailSize; omega)⟩

theorem Remainder.only (ny : mem y (slot A (tailSize k₀))) (q : Ordinary l₀ y) :
    y = zero A := by
  obtain ⟨j,n,rfl⟩ := (below_slot _ _ _).mp ny
  by_cases h : j = 0
  · subst j
    rfl
  have u : Kind l₀ (slot A j) (role A j) := ⟨_,cfg.marks.get (Nat.zero_le _) n⟩
  rw [role,if_neg h] at u
  split at u
  · exact (Ordinary.off_chip cfg.marks.unique q (.inl u) rfl).elim
  split at u
  · exact (Ordinary.off_chip cfg.marks.unique q (.inr u) rfl).elim
  exact (Ordinary.off_exit cfg.marks.unique q u rfl).elim

theorem Remainder.no_high (h : mem b i) (p : HasPlace f i (zero A)) : False := by
  obtain ⟨_,_,r,_,_,v⟩ := p
  obtain rfl := cfg.words.unique cfg.root r
  exact opposite cfg.base.locked.1.finish (cfg.base.locked.1.span v).2 h

theorem Remainder.stops (q : Link f i (zero A) x) : False := by
  obtain ⟨_,r,p⟩ := q
  obtain rfl := cfg.words.unique cfg.root r
  exact cfg.base.stop _ _ p

theorem Remainder.no_tickets (op cost : Class₂ A) (Θ₀ cap tickets : Obj A) :
    TicketRows op cost k₀ b (slot A (tailSize k₀)) p₀ f l₀ (tag₁ A) (tag₁ A) tickets Θ₀ cap := by
  have eq (y) (h : mem y (tag₁ A)) : y = zero A :=
    ((later_one A).2 _ h).resolve_left (SetTree.zero _ _)
  refine ⟨?_,?_,?_⟩
  · intro y i n h q
    obtain rfl := eq _ n
    exact (cfg.no_high h q).elim
  · intro y i _ _ _ n h q
    obtain rfl := eq _ n
    exact (cfg.no_high h q).elim
  intro y _ _ _ _ _ n p
  obtain rfl := eq _ n
  exact (cfg.stops p).elim
end

theorem Remainder.localRows :
    LocalRows b (slot A (tailSize k₀)) f l₀ (tag₁ A) (tag₁ A) := by
  have n := cfg.base.locked.1
  have sz : SizeAt f (zero A) b := ⟨_,cfg.root,n⟩
  obtain ⟨_,r⟩ := plus s n.finish (zero_ord A)
  obtain rfl := r.zero_right
  refine ⟨fun _ => id,?_,?_⟩
  · intro y h
    have eq : y = zero A := ((later_one A).2 _ h).resolve_left (SetTree.zero _ _)
    subst y
    refine ⟨cfg.words.total.domain cfg.root,⟨cfg.normal,⟨_,zero A,sz,full _ _,r⟩,?_⟩,
      fun _ q => ⟨_,.refl _ _,fun _ => cfg.stops,SizeAt.place sz q⟩,
      fun _ h p => (cfg.no_high h p).elim⟩
    intro i v z q l
    obtain rfl := cfg.words.unique cfg.root q
    right
    refine ⟨sz,?_⟩
    obtain ⟨_,_,p,k,j,_⟩ := cfg.base
    obtain ⟨_,_,t⟩ := l
    rcases j.part.mp t with a|a
    · obtain ⟨rfl,rfl,rfl⟩ := p.segment a.1
      exact .inr ⟨Le.same a.2.2 (first_le (Le.ord a.2.2 p.1.finish) a.2.1) p.1.finish,rfl⟩
    exact .inl (k.segment a.1).2.2
  intro y x i a h
  obtain ⟨v,k,_⟩ := show Link f i y x from h
  have e := cfg.only (cfg.words.total.domain k) a
  subst y
  exact (cfg.stops h).elim

#print axioms Remainder.localRows
#print axioms Remainder.no_tickets

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
