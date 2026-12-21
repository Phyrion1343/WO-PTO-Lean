import OneYTruth.WeakTR.PortRedSeams

/-! §6.2, (14) and (15) for the entire strict cone in one fixed larger directory. -/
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
variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.ord : IsOrd bound := member_ord (Rules.Book.dom rs.book) rs.finish.1

theorem Reserve.lift_marks (lab : MarkedBy d l₀ top) : MarkedBy d l₀ T :=
  ⟨rs.weights.ord,rs.weights.ord.1 _ rs.marks.1 _ lab.2.1,
    fun i m h v => rs.weights.ord.1 _ rs.marks.1 _ (lab.2.2 _ _ h v)⟩

theorem Reserve.index_lt (n : mem m Θ₀) : mem m Θ₁ := rs.coords.ord.1 _ rs.tickets.1 _ n

/-- Choose one single list of cuts for the whole cone. Each of the old
c-blocks returns to its own former right endpoint after every insertion. -/
theorem Reserve.absorbed (src : Frame d p₀ f l₀) (lab : MarkedBy d l₀ top)
    (fire : Firing d p₀ f l₀ u x c) (nap : Rest d p₀ f l₀ x k₀ z) (after : mem z u)
    (pos : mem (zero A) r) (coord : mem r cap) (size : mem a' (omega A))
    (full : ∀ j, InPort j bound → Link f' j u' x') :
    ∃ m F h, RedPrice cost p₀ l₀ u m ∧ mem m Θ₀ ∧ Series op m r F ∧
      (∀ n, mem (F n) cap) ∧ Times F a' h ∧ ListAt f' u' x' bound a' h ∧
      ∀ y t w, mem y d → Interior f l₀ c x y → mem t Θ₀ →
        PaysFor cost d p₀ l₀ x z y t → op t (pair r w) →
        mem m t ∧ ∀ i v, Time F i v → mem v w ∧ op t (pair v w) := by
  have marks := rs.lift_marks s lab
  obtain ⟨m,p,n⟩ := red_price s src marks rs.weights fire
  obtain ⟨F,ser,k,absorbs⟩ := rs.coords.segment s (rs.index_lt s n) coord
  obtain ⟨_,_,h,q⟩ := red_seams s rs.coords (rs.index_lt s n) ser k size pos (rs.ord s) rs.above full
  refine ⟨_,_,_,p,n,ser,k,h,q,?_⟩
  intro y t w l cone nt paid width
  have drop := red_strict s src marks rs.weights fire nap after l cone p paid
    (member_ord rs.weights.cap nt)
  refine ⟨drop,?_⟩
  rintro i v ⟨j,_,rfl⟩
  exact absorbs _ _ (rs.index_lt s nt) drop width j

#print axioms Reserve.absorbed

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
