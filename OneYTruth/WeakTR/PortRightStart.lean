import OneYTruth.WeakTR.PortHeatPayment

/-! Section 7.1. Start the simple game at arity one, with exactly m+1 unheated groups. -/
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

def RightStart (m : ℕ) (x : Obj A) :=
  ∃ w, StandardHead (tag₁ A) w ∧ Start (m+1) (tag₁ A) w x

theorem right_start (A : Numbers B) (m : ℕ) : ∃ x : Obj A, RightStart m x := by
  obtain ⟨w,h⟩ := standard s (numeral_ord A (A.raw.S A.raw.zero)) (z_one A)
  obtain ⟨x,r⟩ := start (m+1) (z_one A) h.locked.1 h.stop
  exact ⟨x,w,h,r⟩

theorem RightStart.simple_good (h : RightStart k₀ x) (book : Directory s a J)
    (p : mem (tag₁ A) a) : ¬Bad (SimplePlay J (tag₁ A)) x := by
  obtain ⟨_,r,u⟩ := h
  exact simple_of_locked s _ (sleeping_packets s _).1 book p r u

def PlainTurn (d p f l z : Obj A) :=
  SplitMove (tag₂ A) d p f l z ∨ ∃ u, Bare d p l u ∧ BareMove (tag₂ A) d p f l u z

def RightMove (x z : Obj A) :=
  Framed z ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ PlainTurn d p f l z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RightMove.simple (m : RightMove x z) (J : Class₂ A) :
    SimplePlay J (tag₁ A) x z := by
  obtain ⟨k,_,_,_,_,rfl,c,m⟩ := m
  refine ⟨k,_,_,_,_,rfl,c,?_⟩
  rcases m with t|⟨u,b,t⟩
  · exact .inl t
  exact .inr ⟨u,b,fun h => tag₁₂ A h.1.symm,.inl t⟩

theorem RightStart.terminates (h : RightStart k₀ x) : ¬Bad RightMove x := by
  obtain ⟨J,bk⟩ := directory s (omega_ord A)
  rintro ⟨F,k,q,r⟩
  exact h.simple_good s bk (full _ _) ⟨F,k,q,fun i => (r i).simple J⟩

#print axioms RightStart.terminates

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
