import OneYTruth.WeakTR.PortStaffStart

/-! §6.3. Read the first star after the stretched endpoint and pay with the previous induction case. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.wake_pay (locked : LockedAssertion s A k₀) (src : Frame d p₀ f l₀)
    (look : lookup f u w) (sol : Kind l₀ u (solid A)) (adr : Link f (tag₁ A) u x)
    (word : Word (zero A) bound w) (pos : mem (zero A) e) (coord : mem e cap)
    (pad : ∀ j, Span e bound j → AtPos w j (star A)) :
    ∃ v y z j, Uniform (zero A) e (formal A) v ∧ Start k₀ e v y ∧ K e y ∧
      Register.Later e j ∧ Install p₀ f l₀ u e y z ∧ Act K (tag₁ A) bound p₀ f l₀ u z := by
  have lt := (rs.ord s).1 _ rs.above _ coord
  have oe := member_ord rs.coords.cap coord
  obtain ⟨j,o,h⟩ := ordinal_next oe
  have l := Prices.later_le h (rs.ord s) lt o
  have jd := o.1 _ h.1 _ pos
  obtain ⟨v,r⟩ := uniform oe (.inl pos) (formal A)
  obtain ⟨y,st⟩ := start k₀ pos r.1 r.noReal
  have kl := open_of_locked s k₀ locked rs.book e v y
    ((Rules.Book.dom rs.book).1 _ rs.finish.1 _ lt) r st
  rcases st with ⟨_,_,_,_,_,_,rfl,cfg⟩
  obtain ⟨z,ins⟩ := install s src (src.full.domain look) (cfg.template s r)
    rs.frozen.closed rs.frozen.numbers look word (.inl lt)
  have g := RealFirst.guards ⟨_,(Link.address src.words look).mp adr⟩ word (src.initial s look)
  refine ⟨v,_,z,j,r,⟨_,_,_,_,_,_,rfl,cfg⟩,kl,h,ins,⟨.inr ⟨_,_,adr⟩,w,j,e,_,look,g,
    .inr ⟨sol,_,⟨_,look,word⟩,jd,l⟩,.inr ⟨l,.inr (pad _ ⟨h.1,l⟩),pos,h.1,?_,kl⟩,ins⟩⟩
  intro i y a
  obtain ⟨_,_,part⟩ := a
  have t := (word.span part).2
  rcases SetTree.Build.compare _ _ (t.ord word.finish) oe with m|m|m
  · exact .inl m
  · exact .inr m
  exact (Outside.ne (.inr (.inl rfl)) _ (word.unique (pad _ ⟨m,t⟩) ⟨_,_,part⟩)).elim

#print axioms Reserve.wake_pay

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
