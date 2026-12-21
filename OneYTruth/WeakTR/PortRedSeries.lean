import OneYTruth.WeakTR.PortRedPrice

/-! The seam after j copies of a red heat step, including nonstandard model-finite j. -/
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

def Time (F : N → Obj A) (i v : Obj A) := ∃ n, num A n = i ∧ F n = v

theorem time_low (h : Indexed F) : WRel (Time F) := by
  intro X Γ i v p q
  refine Defined.exN ?_
  intro Y Δ π m n k
  exact (Defined.arithmetic s ((Expr.num A k).eq (p.comp (m.ground B)))).and
    (Countable.graph s h k (q.comp (m.ground B)))

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Time.single (F : N → Obj A) : Single (Time F) := by
  rintro i v w ⟨n,rfl,rfl⟩ ⟨k,e,rfl⟩
  rw [SetTree.injective A e]

theorem Time.total (F : N → Obj A) (n : mem i (omega A)) : ∃! v, Time F i v := by
  obtain ⟨k,rfl⟩ := (numbers _ _).mp n
  exact ⟨_,⟨k,rfl,rfl⟩,fun _ p => Time.single F p ⟨k,rfl,rfl⟩⟩

theorem Time.ord (ser : Series op m x F) (q : Time F i v) : IsOrd v := by
  obtain ⟨n,_,rfl⟩ := q
  exact ser.ord _

theorem Time.start (ser : Series op m x F) : Time F (zero A) x :=
  ⟨_,rfl,ser.start⟩

theorem Time.step (ser : Series op m x F) (p : Time F i v) (q : Time F j w)
    (l : Register.Later i j) : op m (pair v w) := by
  obtain ⟨n,rfl,rfl⟩ := p
  obtain ⟨k,rfl,rfl⟩ := q
  have u : Register.Later (num A n) (num A (A.raw.S n)) :=
    ⟨(SetTree.successor A n _).mpr (.inr rfl),fun _ => (SetTree.successor _ _ _).mp⟩
  have e := later_same l u (numeral_ord _ _) (numeral_ord _ _)
  rw [SetTree.injective A e]
  exact ser.next _

end

theorem Time.above (bank₀ : Bank op T b cap) (pos : mem m T) (ser : Series op m x F)
    (p : Time F i v) : Le x v := by
  obtain ⟨n,_,rfl⟩ := p
  refine Countable.along s (Q:=fun v => Le x v) ser.code
    (fun u => le_def s (.const _ x) u) ?_ ?_ n
  · exact .inr ser.start.symm
  intro n a
  have k := (bank₀.rule _ pos _ _).mp (ser.next n)
  exact .inl (a.up k.1 k.2.1)

#print axioms Time.above
#print axioms Time.step

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
