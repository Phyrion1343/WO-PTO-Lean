import OneYTruth.WeakTR.PortWakePay

/-! §6.3. Binding the head keeps every old boundary. Each other column is a single real segment. -/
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

theorem Bind.keeps_head (v₀ : Uniform (zero A) e (formal A) v)
    (pos : mem (zero A) e) (eq : Bind D e v w y)
    (len : Word (zero A) d w) (le : Le e d) :
    Word (zero A) e y ∧ Restrict w (zero A) e y := by
  have width : WordAt e e e e := ⟨v₀.1.finish,pos,.inr rfl,.inr rfl,.inr rfl⟩
  obtain ⟨r,_,_,cut,uniq,j⟩ := (open_seal v₀).bind_root s width v₀.1 eq len le
  obtain rfl := uniq.1.empty
  obtain rfl := j.unique (Join.emptyRight _)
  exact ⟨r,cut⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem real_move (h : Uniform (zero A) c (Addr x) w) (n : mem (zero A) c)
    (k : Uniform (zero A) c (Addr y) z) (r : D x y) (u : Single D) :
    Transport Eq D w z := by
  intro a
  constructor
  · intro l
    obtain ⟨_,_,_,rfl,_,_⟩ := k.1.bounded _ l
    obtain ⟨rfl,rfl,rfl⟩ := k.segment l
    exact ⟨_,(h.2 _ ⟨n,.inr rfl⟩).1,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inl ⟨_,_,rfl,rfl,r⟩⟩
  rintro ⟨_,l,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  obtain ⟨rfl,rfl,rfl⟩ := h.segment l
  obtain ⟨_,v,rfl⟩ := t.real
  obtain rfl := u v r
  exact (k.2 _ ⟨n,.inr rfl⟩).1

theorem Bind.real_letter (h : Uniform (zero A) c (Addr x) w)
    (n : mem (zero A) c) (t : Bind D e w v z) (r : D x y) (u : Single D) :
    Uniform (zero A) c (Addr y) z := by
  obtain ⟨_,k⟩ := uniform h.1.finish (.inl n) (Addr y)
  obtain rfl := t.unique s h.1 (.inl ⟨from_real h n,real_move h n k r u⟩)
  exact k

#print axioms Bind.keeps_head
#print axioms Bind.real_letter

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
