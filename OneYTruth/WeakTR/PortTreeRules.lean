import OneYTruth.WeakTR.PortTreeCopies

/-! Tree and mark data of the three static moves. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

def Rewrite (d p l e q t x : Obj A) :=
  (Register.Later x d ∧ x ≠ zero A ∧ e = x ∧ Exact (lookup p) x q ∧
      ∃ m, TrimLabels p l x m t) ∨
    ∃ m a b g h, Exposed d p l x m ∧ (x = zero A → a = zero A) ∧
      AddressMap x d a b g e h ∧ SiblingEdges p g h q ∧ SiblingData l g x m e t

theorem rewrite_of_turn (step : StaticTurn d p₀ f l₀ y) :
    ∃ e q w t x, y = Diagram e q w t ∧ Rewrite d p₀ l₀ e q t x := by
  rcases step with ⟨x,m,a,lock,ex,_,_,_,_,_,_,_,rfl,k,ed,_,lab⟩|⟨x,tip,ne,r⟩
  · exact ⟨_,_,_,_,x,rfl,.inr ⟨m,a,_,_,_,ex,lock,(packed_iff s).mp k,ed,lab⟩⟩
  rcases r with ⟨_,_,_,rfl,p,_,l⟩|⟨m,_,_,_,rfl,p,_,l⟩
  · exact ⟨_,_,_,_,x,rfl,.inl ⟨tip.1,ne,rfl,p,_,.inl ⟨rfl,l⟩⟩⟩
  exact ⟨_,_,_,_,x,rfl,.inl ⟨tip.1,ne,rfl,p,m,.inr l⟩⟩

variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rewrite.cut : mem x d := by
  rcases rw₀ with a|⟨_,_,_,_,_,_,_,sm,_⟩
  · exact a.1.1
  exact sm.first

omit [Nonempty R] in
theorem Rewrite.limit : Le x e := by
  rcases rw₀ with a|⟨_,_,_,_,_,_,_,sm,_⟩
  · exact .inr a.2.2.1.symm
  exact .inl (sm.target s (sm.original s sm.first))

variable (src : Frame d p₀ f l₀)
include src

omit [Nonempty R] in
theorem Rewrite.prefix (n : mem i x) : lookup p₀ i j ↔ lookup p₁ i j := by
  rcases rw₀ with ⟨_,_,rfl,p,_⟩|⟨_,_,_,_,_,_,_,sm,ed,_⟩
  · exact p.before _ _ n
  have ni := sm.ord.1 _ sm.first _ n
  have t := sm.original s ni
  rw [Encodes.eq ed,sibling_iff s src sm t]
  constructor
  · exact fun p => ⟨_,p,sm.original s (src.tree.inside _ _ ni p)⟩
  rintro ⟨_,p,u⟩
  obtain rfl := sm.single _ u (sm.original s (src.tree.inside _ _ ni p))
  exact p

theorem Rewrite.mark (n : mem i x) (ne : ¬lookup p₀ x i)
    (l : MarkAt l₀ i y) (r : MarkAt l₁ i z) : y = z := by
  obtain ⟨_,p⟩ := r
  rcases rw₀ with ⟨_,_,rfl,_,_,t⟩|⟨_,_,_,_,_,_,_,sm,_,lab⟩
  · exact MarkAt.unique src.data.single l ⟨_,(t.keep src n ne).mp p⟩
  obtain ⟨_,q⟩ := l
  rcases lab.at_tile s sm (sm.original s (sm.ord.1 _ sm.first _ n)) src.data.single q
    with ⟨_,r⟩|⟨rfl,_⟩
  · exact (pair_split (lab.1.single r p)).2
  exact (SetTree.irrefl _ n).elim

#print axioms Rewrite.mark

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
