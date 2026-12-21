import OneYTruth.WeakTR.PortExposeView

/-! A padded standard head has exactly the required external letters. Both visible carriers are solid. -/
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

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀) (tr₀ : Three bound m w' g' p₁ f' l₁)
    (show₀ : Exposure A k₀ v)
include cfg tr₀ show₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exposure.letters (tickets : Obj A) (lt : mem b bound) :
    RowLetters (lookup v) b bound (tag₁ A) (tag₁ A) tickets f l₀ f' := by
  intro i y h n p q r t₀
  obtain ⟨rfl,rfl⟩ := show₀.first cfg p q
  obtain rfl := tr₀.words.unique tr₀.columns.root r
  obtain rfl := cfg.words.unique cfg.root t₀
  have l := cfg.base.locked
  have z := tr₀.root.locked
  refine ⟨fun _ => ?_,fun _ => ?_,fun h => (h (z_one A)).elim⟩
  · intro j x m₀ _ read
    have pos : mem (zero A) j := by obtain ⟨_,_,u⟩ := read; exact (l.1.span u).1
    rcases first_le (m₀.ord l.1.finish) pos with hj|hj
    · have h := l.2.2 j ⟨hj,m₀⟩
      rw [l.1.unique read h]
      exact z.2.2 j ⟨hj,.inl (m₀.up z.1.finish lt)⟩
    subst j
    rw [l.1.unique read l.2.1]
    exact z.2.1
  intro a e sz c₀ j h
  obtain ⟨_,ls,wl⟩ := sz
  obtain rfl := cfg.words.unique cfg.root ls
  have ab := word_length wl l.1
  subst a
  obtain rfl := c₀.low l.1.finish (.inr rfl)
  exact z.2.2 j ⟨(first_le l.1.finish cfg.pos).up (h.2.ord z.1.finish) h.1,h.2⟩

omit [Nonempty N] [Nonempty R] in
theorem Exposure.payload (src : Frame (slot A (tailSize k₀)) p₀ f l₀) :
    Payload (lookup v) bound (tag₁ A) p₀ l₀ f' l₁ := by
  have au := show₀.audience s cfg tr₀
  constructor
  · intro i y j x k p q r _
    obtain ⟨rfl,rfl⟩ := show₀.first cfg q (.inl r.owner)
    have n := (show₀.limits p).1
    have h : i ≠ zero A := by
      rintro rfl
      exact Ordinary.off_chip src.data.single (show Ordinary l₀ (zero A) from .inl cfg.normal)
        r.chip (show₀.unique p show₀.at_root)
    obtain ⟨_,a⟩ := (tr₀.words.total.2 _ n).exists
    obtain ⟨_,u,_,_⟩ := tr₀.columns.rest _ _ a h
    have b₀ := tr₀.word a
    obtain rfl := word_length u.1 b₀
    exact ⟨fun _ => ⟨tr₀.kind n,⟨_,a,b₀⟩,filled tr₀.words.total a u⟩,
      fun k => (k (z_one A)).elim⟩
  intro i y j x p q r _
  obtain ⟨rfl,rfl⟩ := show₀.first cfg q (.inl (ViaT.owner r))
  exact (au.no_red_exit src cfg.staff p r (z_one A)).elim

#print axioms Exposure.letters
#print axioms Exposure.payload

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
