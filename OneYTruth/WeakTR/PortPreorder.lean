import OneYTruth.WeakTR.PortEarlier

/-! Preorder on the bottom forest. Every bottom edge spans a complete interval of descendants. A bottom root in the interval is excluded. -/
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

def Under (K : Class₂ A) (v x : Obj A) := Trace K v x ∧ mem x v

structure Preorder (K : Class₂ A) (d : Obj A) extends Row K d where
  interval : ∀ v x i, mem v d → K v x → mem i v → mem x i → ∃ j, K i j ∧ Le x j

def Descend (K : Class₂ A) (d x : Obj A) :=
  ∀ v, mem v d → Le x v → Trace K v x

variable (b₀' : Preorder K d)
include b₀'


theorem Preorder.edge_interval (l : mem u d) (q : K u x)
    (m : Le i u) (n : Le x i) : Trace K i x := by
  let P (z : Obj A) := Le z u → Le x z → Trace K z x
  have p : Wide P := by
    intro X Γ z a
    exact (le_def s a (.const _ u)).imp ((le_def s (.const _ x) a).imp
      (trace_low s b₀'.low a (.const _ x)))
  refine Wide.induct s (P:=P) p ?_ i m n
  intro z ih r t
  rcases r with h|rfl
  · rcases t with g|rfl
    · obtain ⟨j,c,y⟩ := b₀'.interval _ _ _ l q h g
      have a := b₀'.back (b₀'.ord.1 _ l _ h) c
      exact (Trace.edge c).trans (ih _ a (.inl ((member_ord b₀'.ord l).1 _ h _ a)) y)
    exact .refl _ _
  exact .edge q

theorem Preorder.trace_interval (l : mem u d) (q : Trace K u x)
    (m : Le i u) (n : Le x i) : Trace K i x := by
  let P (z : Obj A) := Le z i → Trace K i z
  have p : Wide P := by
    intro X Γ z a
    exact (le_def s a (.const _ i)).imp (trace_low s b₀'.low (.const _ i) a)
  have step (v w : Obj A) (r : mem v d) (k : K v w) (h : P v) : P w := by
    intro t
    rcases SetTree.Build.compare _ _ (member_ord b₀'.ord r) (m.ord (member_ord b₀'.ord l))
      with y|y|y
    · exact (h (.inl y)).trans (.edge k)
    · exact (h (.inr y)).trans (.edge k)
    exact b₀'.edge_interval s r k (.inl y) t
  have a : P u := by
    intro t
    obtain rfl := m.same t (member_ord b₀'.ord l)
    exact .refl _ _
  exact q.induct s (S:=P) b₀'.inside l p a step n

theorem Preorder.over (l : mem u d) (q : Trace K u x)
    (m : Le i u) (n : mem x i) : ∃ j, K i j ∧ Le x j := by
  have h := b₀'.trace_interval s l q m (.inl n)
  have t := m.up b₀'.ord l
  obtain ⟨j,r,y⟩ := (h.first s b₀'.inside t b₀'.low).resolve_left
    (fun e => SetTree.irrefl _ (e ▸ n))
  have g := b₀'.inside _ _ t r
  exact ⟨_,r,y.le s b₀'.inside g (member_ord b₀'.ord g) (fun _ _ h k => b₀'.back h k)⟩

#print axioms Preorder.over
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
