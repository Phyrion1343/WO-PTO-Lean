import OneYTruth.WeakTR.PortRightPreorder

/-! The positive positions and the top values are read from the genuine initial diagram. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

variable (cfg : Formed (M+1) (tag₁ A) (slot A 2) w g t p₀ f l₀)
include cfg

section
omit s [Nonempty R] [Nonempty O]

theorem start_head (r : StandardHead (tag₁ A) w) :
    ReadColumn ht₀ M A.raw.zero (AtStart A M) f l₀ (zero A) (slot A 7) := by
  have c := (Seed.packets (le_refl M)).1
  have n : 7 < (Seed.F M).values.length := old_point (i:=0) (Nat.succ_pos _)
  refine ⟨_,_,_,_,cfg.root,cfg.word,slot_next A 1,chip_stats ht₀ A c n,
    .inl ⟨.inl cfg.normal,rfl⟩,?_⟩
  intro i z l
  have u : Span (zero A) (tag₁ A) i := by
    obtain ⟨_,_,p⟩ := l
    exact cfg.word.span p
  have eq := Le.same u.2 (first_le (Le.ord u.2 cfg.word.finish) u.1) cfg.word.finish
  subst i
  exact .inl ⟨cfg.word.unique l r.locked.2.1,rfl,rfl,chip_leg ht₀ A c n (z_one A) (slot_next A 1).1⟩

omit [Nonempty N] in
theorem start_tip {j : ℕ} (n : j < length (M+1)) (l : 0 < j) :
    TopTag l₀ (slot A j) (slot A (tipIndex j)) := by
  unfold tipIndex
  split
  next h => exact .inl ⟨.inr (cfg.exit n l.ne' h).1,rfl⟩
  next h =>
    by_cases q : j%3 = 1
    · exact .inr ⟨.inl (cfg.viaF n q).1,rfl⟩
    exact .inr ⟨.inr (cfg.viaG n (by omega)).1,rfl⟩

omit [Nonempty N] in
theorem start_word {j : ℕ} (n : j < length (M+1)) (l : 0 < j) :
    ∃ v, lookup f (slot A j) v ∧ Uniform (zero A) (slot A (shoulder j)) (Addr (zero A)) v := by
  refine ⟨_,cfg.words.get (Nat.zero_le _) n,?_⟩
  rw [letter,if_neg l.ne',shoulder]
  split
  · exact cfg.tip
  exact cfg.chips

theorem start_read (r : StandardHead (tag₁ A) w) (p : AtStart A M i x) :
    ReadColumn ht₀ M A.raw.zero (AtStart A M) f l₀ i x := by
  obtain ⟨j,k,rfl,rfl⟩ := p
  rcases Nat.eq_zero_or_pos j with rfl|l
  · exact start_head ht₀ cfg r
  have n := old_point k
  have c := first_packet k l
  obtain ⟨z,a,b⟩ := start_word cfg k l
  refine ⟨_,_,_,_,a,b.1,slot_next A _,chip_stats ht₀ A c n,start_tip cfg k l,?_⟩
  intro r₀ v u
  have e := uniform_letter b u
  obtain ⟨_,_,m⟩ := u
  obtain ⟨pos,le⟩ := b.1.span m
  exact .inr ⟨_,_,e,AtStart.zero _ _,chip_leg ht₀ A c n pos
    (Le.up le (numeral_ord _ _) (slot_next A _).1)⟩
end

#print axioms start_read

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
