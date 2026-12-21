import OneYTruth.WeakTR.PortRightOwner
import OneYTruth.WeakTR.ReadRoots
import OneYTruth.WeakTR.LiftAnswer
import OneYTruth.WeakTR.MinDigits

/-! In the absence of hidden gates, read the last ordinary leg or the unique external leg. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

def OrdinaryEnd (D : Class₂ A) (M : ℕ) (ι : N) (f l i x r : Obj A) :=
  CanPay f l i r ∧ ((∃ j y, Link f r i j ∧ D j y ∧ Leg M ι r x y) ∨
    (r = tag₁ A ∧ Leg M ι r x (slot A 3) ∧ ∀ t j, ¬Link f t i j))

section
omit s [Nonempty R] [Nonempty O]

theorem Matches.first_out (t : D i x) (sz : SizeAt f i (tag₁ A))
    (e : Leg M ι₀ (tag₁ A) x (slot A 3)) : ∀ r j, ¬Link f r i j := by
  intro r j h
  obtain ⟨_,p,g⟩ := mt₀.at_real t h
  obtain ⟨_,l,a⟩ := sz
  obtain ⟨_,_,v⟩ := (Link.address mt₀.frm.words l).mp h
  have le := a.span v
  obtain rfl : r = tag₁ A :=
    Le.same le.2 (first_le (Le.ord le.2 a.finish) le.1) a.finish
  exact mt₀.not_base p (g.unique ht₀ e)

theorem Matches.read_end (t : D i x) (sz : SizeAt f i r) (p : mem (zero A) r)
    (can : CanPay f l₀ i r) : OrdinaryEnd D M ι₀ f l₀ i x r := by
  refine ⟨can,?_⟩
  obtain ⟨_,_,_,_,l,w,_,_,_,v⟩ := mt₀.rows t
  obtain rfl := sz.unique mt₀.frm.words ⟨_,l,w⟩
  obtain ⟨_,_,_,g⟩ := w.reads _ ⟨p,.inr rfl⟩
  rcases v _ _ ⟨_,_,g⟩ with ⟨_,rfl,_,e⟩|⟨_,_,rfl,a,b⟩
  · exact .inr ⟨rfl,e,mt₀.first_out t sz e⟩
  exact .inl ⟨_,_,⟨_,l,_,_,g⟩,a,b⟩

theorem Matches.end_cases (t : D u x) :
    Chip l₀ u ∨ ∃ r h, Register.Later r h ∧ Stats ht₀ A M ι₀ x h (tag₁ A) ∧
      OrdinaryEnd D M ι₀ f l₀ u x r := by
  rcases mt₀.frm.points _ (mt₀.ends t).1 with ⟨k,_,sz,p⟩|⟨k,_,sz,p⟩|⟨_,_,a,_⟩|e
  · obtain ⟨_,l,v⟩ := mt₀.normal_tip t sz (.inl k)
    exact .inr ⟨_,_,l,v,mt₀.read_end t sz p (.inl (.inl ⟨k,sz⟩))⟩
  · have q := mt₀.ordinary (.inr k)
    exact (tag₀₁ A (pair_split (q.unique mt₀.frm.data.single k)).2).elim
  · exact .inl a.chip
  obtain ⟨_,l,v⟩ := mt₀.normal_tip t e.2.2.2.1 (.inr e.1)
  exact .inr ⟨_,_,l,v,mt₀.read_end t e.2.2.2.1 (z_one A) (.inr ⟨e.1,rfl⟩)⟩
end
#print axioms Matches.end_cases

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
