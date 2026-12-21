import OneYTruth.WeakTR.PortOldReplies

/-! The boundary used at a later query is the surviving boundary, not the initial arity. An actual copy seam cannot go to the left of that boundary. -/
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

def Live (g x r m k : Obj A) :=
  mem (zero A) m ∧ Represents x r m k g ∧
  (∃ y, Address g m y) ∧ (m = tag₁ A ∨ ¬Address g m x)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.no_cross (p : Live g x r m k) (o : IsOrd k) (l : Span m k j)
    (q : CutAt f u x j r') (c : HasWords f d) (a₀ : lookup f u g) : Le m r' := by
  have v := l.2.ord o
  have n := member_ord v l.1
  have j₀ := (first_le n p.1).up v l.1
  rcases p.2.2.2 with h|h
  · rw [h]
    exact first_le (member_ord v q.1) (q.2.1.resolve_left (fun eq => SetTree.irrefl _ (eq ▸ j₀)))
  rcases SetTree.Build.compare _ _ n (member_ord v q.1) with y|y|y
  · exact .inl y
  · exact .inr y
  exact (h ((Link.address c a₀).mp (q.2.2 m ⟨y,.inl l.1⟩))).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.external (p : Live g x r m k) (q : External J g j i y) : Le m i := by
  obtain ⟨z,w⟩ := p.2.2.1
  exact q.2.2.2.1 _ _ w

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.initial (h : Splice f g m b w) (v : Word (zero A) a f)
    (q : Locked b g) (u : Le m a) (n : Le (tag₁ A) m)
    (t : ∀ i, InPort i a → Address f i x) : Live w x m (tag₁ A) b := by
  obtain ⟨p,l⟩ := initial_names h v q u n t
  exact ⟨z_one A,l,⟨_,p⟩,.inl rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.name (p : Live g x r m k) (l : Span m k j) (h : Address g j x) :
    Le j r := by
  rcases (p.2.1 j l _).mp h with t|⟨_,t⟩
  · exact t.1
  exact (tag₀₂ A (pair_split t).1).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.dummy (p : Live g x r m k) (l : Span m k j) (h : AtPos g j (star A)) :
    mem r j := by
  rcases (p.2.1 j l _).mp h with ⟨_,t⟩|t
  · exact (tag₀₂ A (pair_split t).1.symm).elim
  exact t.1

#print axioms Live.no_cross
#print axioms Live.initial
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
