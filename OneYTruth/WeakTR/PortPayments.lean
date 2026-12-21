import OneYTruth.WeakTR.PortCurrent

/-! The remaining moves of §6.2, after separating the opening case. -/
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


def Follows (op cost K : Class₂ A) (n : ℕ) (b bound Θ₀ cap y z : Obj A) :=
  ∃ d p f l e q h t homes reds tickets, ∃ D : Class₂ A,
    z = Diagram d p f l ∧ mem (zero A) reds ∧
    Display op cost n D b bound Θ₀ cap d p f l homes reds tickets e q h t ∧
    LockedPlay K bound y (Diagram e q h t)

def VisibleTurn (J : Class₂ A) (n : ℕ) (b d p f l reds z y : Obj A) :=
  SplitMove (tag₁ A) d p f l z ∨ ∃ u, Bare d p l u ∧ u ≠ zero A ∧
    ¬Dormant n d p f l reds u ∧
    (BareMove (tag₁ A) d p f l u z ∨ AnswerAt J b p f l u z y)

def Payments (J K op cost : Class₂ A) (n : ℕ) (b scene bound Θ₀ cap : Obj A) :=
  ∀ ⦃D : Class₂ A⦄ ⦃d p f l homes reds tickets e q h t z y⦄,
    Display op cost n D b bound Θ₀ cap d p f l homes reds tickets e q h t →
    mem (zero A) reds → SimpleRecord b (Diagram d p f l) →
    mem (Diagram d p f l) scene → mem z scene → mem y scene → Framed z →
    VisibleTurn J n b d p f l reds z y →
    Follows op cost K n b bound Θ₀ cap (Diagram e q h t) z
variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (head : StandardHead b w) (sv : SimpleRecord b (Diagram d p₀ f l₀))
    (first : mem (zero A) reds) (look : lookup f (zero A) w)
    (here₀ : mem (Diagram d p₀ f l₀) scene)
include sv first look here₀ head

theorem Display.advance (locked : LockedAssertion s A k₀)
    (pay : Payments J K op cost k₀ b scene bound Θ₀ cap)
    (bad : Bad (LockedPlay J b) (Diagram d p₀ f l₀)) :
    ∃ z y, Bad (LockedPlay J b) z ∧ Current op cost k₀ b bound Θ₀ cap scene w z y ∧
      LockedPlay K bound (Diagram e p₁ f' l₁) y := by
  obtain ⟨z,y,iz,iy,step,bz⟩ := rs.choices _ here₀ bad
  have mv := step.forget
  obtain ⟨fr,_,_,_,_,eq,_,turn⟩ := step
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  by_cases h : ∃ u, Bare d p₀ l₀ u ∧ Dormant k₀ d p₀ f l₀ reds u
  · obtain ⟨_,t,n⟩ := h
    obtain ⟨_,_,_,_,_,_,k,r,m,_⟩ := dv.opening s rs pos locked sv first head look bad t n
    exact ⟨_,_,bad,r.current s rs pos sv look here₀ k,m⟩
  have v : VisibleTurn J k₀ b d p₀ f l₀ reds z y := by
    rcases turn with p|⟨i,r,n,k⟩
    · exact .inl p
    exact .inr ⟨_,r,n,fun t => h ⟨_,r,t⟩,k⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,k,r,m⟩ :=
    pay dv first sv here₀ iz iy fr v
  obtain ⟨_,_,_,_,eq,t⟩ := retain_word s dv.raw look head.locked (RunMove.unpack.mp mv).2.2
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  exact ⟨_,_,bz,r.current s rs pos (sv.step s mv) t iz k,m⟩

#print axioms Display.advance

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
