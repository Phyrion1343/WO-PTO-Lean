import OneYTruth.WeakTR.PortPacketStart

/-! A single address segment remains one segment, also under a genuine heat raise. -/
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

def Whole (v x : Obj A) := ∃ c, Uniform (zero A) c (Addr x) v

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Whole.exact (h : Whole v x) (q : Word (zero A) b v) :
    Uniform (zero A) b (Addr x) v := by
  obtain ⟨_,k⟩ := h
  obtain rfl := word_length k.1 q
  exact k

theorem Whole.move (p : Whole v x) (q : Word (zero A) b w) (r : Transport D K v w)
    (t : K x y) (d₀ : D (zero A) (zero A)) (a₀ : Single D) (k₀' : Single K) :
    Whole w y := by
  obtain ⟨c,h⟩ := p
  have part {i j z} (e : mem (triple i j z) w) : i = zero A ∧ D c j ∧ z = Addr y := by
    obtain ⟨_,_,_,l,m,n,u⟩ := r.spec.mp e
    obtain ⟨rfl,rfl,rfl⟩ := h.segment l
    exact ⟨a₀ m d₀,n,u.single (.inl ⟨_,_,rfl,rfl,t⟩) k₀'⟩
  refine ⟨b,q,?_⟩
  intro i l
  obtain ⟨_,_,_,e⟩ := q.reads i l
  obtain ⟨rfl,n,rfl⟩ := part e.1
  obtain ⟨_,_,_,u⟩ := q.reads b ⟨Le.down l.2 q.finish l.1,.inr rfl⟩
  obtain rfl := a₀ n (part u.1).2.1
  obtain rfl := u.2.2.same (q.limits u.1).2.2 ((q.limits u.1).2.2.ord q.finish)
  exact e

theorem Whole.copy (p : Whole v x) (q : Word (zero A) b w) (r : Transport Eq K v w)
    (t : K x y) (k₀' : Single K) : Whole w y :=
  p.move q r t rfl (fun _ _ _ m n => m.symm.trans n) k₀'

theorem Whole.only (p : Whole v x) (a : Address v j y) : y = x := by
  obtain ⟨_,h⟩ := p
  exact (pair_split (uniform_letter h a)).2
end

omit [Nonempty N] [Nonempty R] in
theorem Whole.hot (p : Whole v i) (q : Word (zero A) b w) (r : HeatWord c h k v w)
    (t : Image h k i j) (u : Single (Image h k)) : Whole w j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,y,z⟩ := r
  have a := (heating_iff s).mp y
  exact p.move q z t (.inl ⟨a.pivot.1,rfl⟩) a.single u

#print axioms Whole.hot

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
