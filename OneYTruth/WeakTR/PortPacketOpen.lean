import OneYTruth.WeakTR.PortPacketHead

/-! The all-formal initial forest is an actual open template. -/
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

theorem from_real (h : Uniform (zero A) c (Addr x) w) (n : mem (zero A) c) : Plain w := by
  refine ⟨_,w,zero A,n,⟨h.1,fun _ _ r => ⟨_,uniform_letter h r⟩⟩,
    ⟨_,empty_word h.1.finish,?_⟩,Join.emptyRight _⟩
  rintro _ _ ⟨_,_,u,_⟩
  exact (SetTree.zero _ _ u).elim

theorem open_seal (u : Uniform (zero A) b (formal A) w) :
    Sealed (zero A) b b b w := by
  refine ⟨w,zero A,u,⟨empty_word u.1.finish,?_⟩,Join.emptyRight _⟩
  exact fun _ l => (opposite u.1.finish l.2 l.1).elim

theorem open_root (u : Uniform (zero A) b (formal A) w) (n : mem (zero A) b) :
    OpenRoot b w :=
  Sealed.openRoot (b:=b) ⟨u.1.finish,n,.inr rfl,.inr rfl,.inr rfl⟩ (open_seal u)

variable (cfg : Formed k₀ b c w g t p₀ f l₀)
include cfg

theorem Formed.change (v : Word (zero A) b w') (u : NoReal w')
    (q : Codes 0 (length k₀) (letter w' g t) f') : Formed k₀ b c w' g t p₀ f' l₀ :=
  ⟨cfg.pos,cfg.high,cfg.next,v,u,cfg.chips,cfg.tip,cfg.parent,q,cfg.marks⟩

theorem Formed.unchanged (q : Codes 0 (length k₀) (letter w' g t) f')
    (n : i ≠ zero A) (p : lookup f i v) : lookup f' i v := by
  obtain ⟨j,_,l,rfl,rfl⟩ := cfg.words.read.mp p
  have h : j ≠ 0 := by rintro rfl; exact n rfl
  have y := q.get (Nat.zero_le _) l
  simpa only [letter,if_neg h] using y
end

variable (cfg : Formed k₀ b c w g t p₀ f l₀)
include cfg

omit [Nonempty N] [Nonempty R] in
theorem Formed.template (u : Uniform (zero A) b (formal A) w) :
    Template b (slot A (length k₀)) p₀ f l₀ := by
  refine ⟨cfg.word.finish,cfg.pos,cfg.frame s,?_⟩
  intro i v h
  by_cases n : i = zero A
  · subst i
    obtain rfl := cfg.words.unique h cfg.root
    obtain ⟨_,_,k⟩ := open_root u cfg.pos
    exact ⟨.inr ⟨_,_,_,k⟩,fun _ => ⟨_,_,k⟩,cfg.ordMarks⟩
  obtain ⟨_,r,l,_⟩ := cfg.columns.rest _ _ h n
  obtain ⟨_,k⟩ := cfg.parent.rooted _ (cfg.words.total.domain h) n
  exact ⟨.inl (from_real r l),fun a => (a _ k).elim,cfg.ordMarks⟩

omit [Nonempty N] [Nonempty R] in
theorem Formed.make (u : Uniform (zero A) b (formal A) w')
    (q : Codes 0 (length k₀) (letter w' g t) f') :
    MakeA (zero A) b b b (Diagram (slot A (length k₀)) p₀ f l₀)
      (Diagram (slot A (length k₀)) p₀ f' l₀) := by
  have v := cfg.change u.1 u.noReal q
  refine ⟨_,_,_,_,_,rfl,rfl,v.template s u,?_⟩
  intro i x z l r
  by_cases n : i = zero A
  · subst i
    obtain rfl := q.unique r v.root
    exact .inl ⟨rfl,open_seal u⟩
  obtain rfl := q.unique r (cfg.unchanged q n l)
  obtain ⟨_,_,k⟩ := cfg.columns.words.2 _ _ l
  exact .inr ⟨n,fun _ _ _ h => .inl h,_,k,k⟩

#print axioms Formed.make

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
