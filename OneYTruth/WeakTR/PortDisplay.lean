import OneYTruth.WeakTR.PortPayloadFrame

/-! The comparison invariant of §6.1. Foreign words keep every private boundary. -/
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



/-- Real addresses are compared by RowLinks. A private read, in contrast,
uses the actual interval from the word, including its left endpoint. -/
def SameTail (h v : Obj A) :=
  (∀ j r, Outside r → AtPos v j r → AtPos h j r) ∧
    ∀ m k t a, mem (triple m k (privateName t a)) v → mem (triple m k (privateName t a)) h

def RowLetters (D : Class₂ A) (b bound homes reds tickets f l w : Obj A) :=
  ∀ ⦃i y h v⦄, D i y → Ordinary l y → lookup w i h → lookup f y v →
    (mem y homes → ∀ j r, Le j b → Outside r → AtPos v j r → AtPos h j r) ∧
    (mem y reds → ∀ a e, SizeAt f y a → Coord b tickets y a e →
      ∀ j, Span e bound j → AtPos h j (star A)) ∧
    (¬mem y homes → SameTail h v)

structure Display (op cost : Class₂ A) (n : ℕ) (D : Class₂ A)
    (b bound Θ₀ cap d p f l homes reds tickets e q w t : Obj A) : Prop where
  raw : Frame d p f l
  rows : LocalRows b d f l homes reds
  bill : TicketRows op cost n b d p f l homes reds tickets Θ₀ cap
  staff : Staff n d p f l reds
  tables : Tables e q w t
  audience : Audience n D reds e q t d p f l
  links : RowLinks D b homes tickets f l w
  sizes : RowSizes D b bound homes reds tickets f l w t
  letters : RowLetters D b bound homes reds tickets f l w
  payload : Payload D bound reds p l w t

theorem Display.frame
    (r : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (ob : IsOrd bound) (large : mem cap bound) (positive : mem (zero A) b) :
    Frame e p₁ f' l₁ :=
  r.payload.frame s r.raw r.rows r.bill bank₀ next₀ r.tables r.audience r.links r.sizes
    ob large positive r.staff

#print axioms Display.frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
