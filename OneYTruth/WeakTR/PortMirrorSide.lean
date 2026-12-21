import OneYTruth.WeakTR.PortMirrorHead

/-! Off the first column, every saved address belongs to the newly installed copy. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.rename (p : Reflects L lib base w z)
    (q : Transport Eq K w y) (t : ∀ i j k, K i j → L i k → D j k) :
    Reflects D lib base y z := by
  intro c e x h
  obtain ⟨_,_,_,m,rfl,rfl,n⟩ := q.spec.mp h
  rcases p _ _ _ m with ⟨_,_,rfl,v,g⟩|⟨_,_,rfl,u⟩|⟨rfl,k⟩|⟨_,rfl,y⟩
  · obtain ⟨_,j,rfl⟩ := n.real
    exact .inl ⟨_,_,rfl,t _ _ _ j v,g⟩
  · obtain rfl := n.off (private_ne _ _)
    exact .inr (.inl ⟨_,_,rfl,u⟩)
  · obtain rfl := n.off (Outside.ne (.inl rfl))
    exact .inr (.inr (.inl ⟨rfl,k⟩))
  obtain rfl := n.off (private_ne _ _)
  exact .inr (.inr (.inr ⟨_,rfl,y⟩))

theorem WrappedA.nonroot (wa : WrappedA lib base a r d p₀ f l₀ W₀)
    (sv : SimpleRecord base (Diagram d p₀ f l₀))
    (stars : Based (Diagram d p₀ f l₀))
    (sf : Suffix L u' d e') (off : OffRoot L) (o : IsOrd base)
    (l : lookup f i w) (k : lookup W₀ i v) (ne : i ≠ zero A)
    (tr : Transport Eq L w z) :
    ClosedAlphabet v ∧ ∃ c, Word (zero A) c v ∧ Word (zero A) c z ∧ Reflects L lib base v z := by
  have simple := SimpleState.at_diagram.mp sv.2.2.2 _ _ l
  have first := Focused.unpack.mp sv.1.focused _ _ l ne
  have pos := Based.at_diagram.mp stars _ _ l
  have scope := Scope.at_diagram.mp sv.2.2.1 _ _ l
  obtain ⟨_,_,_,_,_,eq,frm,_⟩ := sv.1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,q,_,_,len,sz⟩ := (wa.2 _ _ _ l k).resolve_left (fun h => ne h.1)
  have on₀ := frm.letters l (frm.full.domain l) frm.tree.ord sf.total
  have len' := Transport.retains s tr len sf.low sf.single on₀
  exact ⟨q.alphabet simple first len,_,sz,len',
    Reflects.covered o q len len' scope simple first pos tr on₀ off⟩

#print axioms WrappedA.nonroot

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
