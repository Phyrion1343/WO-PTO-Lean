import OneYTruth.WeakTR.PortPacketUniform

/-! Single address words through both positive steps and sibling copies. -/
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
variable (sm : AddressMap x u a b g e h)
include sm

def CopiedWords (f l x u g h e w : Obj A) :=
  SiblingWords f g h e w ∨ (∃ t, Builds f g h t x u e w) ∨
    (∃ c, HotWords f l c g h x e w)

variable (src : Frame d p₀ f l₀) (tgt : Frame e p₁ f' l₁)
    (wd : CopiedWords f l₀ x u g h e f')
include src tgt wd

omit [Nonempty R] in
theorem one_segment (y₀ : Image g k r v) (q : Image g k i w)
    (ne : i ≠ x) (old : lookup f i z) (seg : Whole z r) (out₀ : lookup f' w y) :
    Whole y v := by
  obtain ⟨_,_,len⟩ := tgt.words.2 _ _ out₀
  have handle (t : Transport Eq (Image h k) z y) : Whole y v :=
    seg.copy len t (sm.origin s y₀) (sm.single _)
  have base (h₀ : k = zero A ∧ lookup f i y) : Whole y v := by
    obtain ⟨rfl,l⟩ := h₀
    obtain rfl := src.full.single old l
    obtain rfl := sm.pos.domain.single y₀ (sm.initial s (sm.coordinates y₀).2.1)
    exact seg
  rcases wd with a|⟨_,a⟩|⟨_,a⟩
  · obtain ⟨_,_,_,t,b,d⟩ := ((Exact.get a).mp out₀).2
    obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order q t)
    obtain rfl := src.full.single old b
    exact handle d
  · rcases (assembled sm a q).mp out₀ with t|⟨_,⟨_,_,l,r⟩|⟨p,_⟩⟩
    · exact base t
    · obtain rfl := src.full.single old l
      exact handle r
    exact (ne p).elim
  rcases (HotWords.get sm a q).mp out₀ with t|⟨_,⟨p,_⟩|⟨_,_,l,r⟩⟩
  · exact base t
  · exact (ne p).elim
  obtain rfl := src.full.single old l
  rcases r with ⟨_,p⟩|⟨_,p⟩
  · exact seg.hot s len p (sm.origin s y₀) (sm.single _)
  exact handle p

#print axioms one_segment

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
