import OneYTruth.WeakTR.PortCargoLow

/-! Internalize the invariant using an actual finite graph for the correspondence. -/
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


def DisplayCode (op cost : Class₂ A) (n : ℕ) (b bound Θ₀ cap : Obj A)
    (r d p f l homes reds tickets e q w t : Obj A) :=
  Frame d p f l ∧ LocalRows b d f l homes reds ∧
  TicketRows op cost n b d p f l homes reds tickets Θ₀ cap ∧ Staff n d p f l reds ∧
  Frame e q w t ∧ Sees n r reds e q t d p f l ∧
  RowLinks (Image r (zero A)) b homes tickets f l w ∧
  RowSizes (Image r (zero A)) b bound homes reds tickets f l w t ∧
  RowLetters (Image r (zero A)) b bound homes reds tickets f l w ∧
  Payload (Image r (zero A)) bound reds p l w t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem DisplayCode.read (h : DisplayCode op cost k₀ b bound Θ₀ cap
    r d p₀ f l₀ homes reds tickets e p₁ f' l₁) :
    Display op cost k₀ (Image r (zero A)) b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁ := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := h
  exact ⟨a,b,c,d,e.tables,sees_iff.mp f,g,h,i,j⟩

theorem displayCode_low (po : WRel op) (pc : WRel cost) (n : ℕ) (b bound Θ₀ cap : Obj A) (r₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (h₀ : Shown B Γ γ) (a₀ : Shown B Γ δ) (t₀ : Shown B Γ ε) (e₀ : Shown B Γ ζ) (q₀ : Shown B Γ η) (w₀ : Shown B Γ ι) (u₀ : Shown B Γ θ) :
    Defined B Γ (fun τ => DisplayCode op cost n b bound Θ₀ cap (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ) (ι τ) (θ τ)) := by
  exact (Defined.and (frame_low s d₀ p₀ f₀ l₀)
    (Defined.and (localRows_low s (Expr.const _ b) d₀ f₀ l₀ h₀ a₀)
    (Defined.and (ticketRows_low s po pc n (Expr.const _ b) d₀ p₀ f₀ l₀ h₀ a₀ t₀ (Expr.const _ Θ₀) (Expr.const _ cap))
    (Defined.and (staff_low s n d₀ p₀ f₀ l₀ a₀)
    (Defined.and (frame_low s e₀ q₀ w₀ u₀)
    (Defined.and (sees_low s n r₀ a₀ e₀ q₀ u₀ d₀ p₀ f₀ l₀)
    (Defined.and (rowLinks_low s r₀ (Expr.const _ b) h₀ t₀ f₀ l₀ w₀)
    (Defined.and (rowSizes_low s r₀ (Expr.const _ b) (Expr.const _ bound) h₀ a₀ t₀ f₀ l₀ w₀ u₀)
    (Defined.and (rowLetters_low s r₀ (Expr.const _ b) (Expr.const _ bound) h₀ a₀ t₀ f₀ l₀ w₀)
    (payload_low s r₀ (Expr.const _ bound) a₀ p₀ l₀ w₀ u₀))))))))))


variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs


theorem Display.code
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b) :
    ∃ r, DisplayCode op cost k₀ b bound Θ₀ cap r d p₀ f l₀ homes reds tickets e p₁ f' l₁ := by
  have sp := dv.audience.spine
  obtain ⟨_,rfl⟩ := code_row s sp.low sp.single dv.tables.size (fun _ _ h => (sp.ends h).1)
  exact ⟨_,dv.raw,dv.rows,dv.bill,dv.staff,dv.visible s rs pos,sees_iff.mpr dv.audience,
    dv.links,dv.sizes,dv.letters,dv.payload⟩

#print axioms Display.code
#print axioms displayCode_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
