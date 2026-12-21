import OneYTruth.WeakTR.PortPaySeams

/-! Shared bottom data for a positive ordinary payment and a thermal payment. -/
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


structure BlockCopy (d p f l u x c a g h e q w t : Obj A) : Prop where
  src : Frame d p f l
  tip : Bare d p l u
  root : Ordinary l x
  path : Trace (lookup p) u x
  map : AddressMap x u c a g e h
  ed : Forest.Edges p g x u q
  wd : CopiedWords f l x u g h e w
  lab : Labels l g e t
  tgt : Frame e q w t

variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockCopy.old (n : mem y u) : mem y d := cp.src.tree.ord.1 _ cp.tip.1.1 _ n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockCopy.stay (n : mem y d) (ne : y ≠ u) : mem y u :=
  (cp.tip.1.2 _ n).resolve_right ne

omit [Nonempty R] in
theorem BlockCopy.rest (p : Image g k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (n : mem z u) : ∃ w, Image g k z w ∧ Rest d' p₂ W₀ l₂ v k₀ w :=
  copy_rest s cp.map (.inr ⟨cp.ed,cp.lab⟩) cp.src cp.tgt cp.wd nap
    (nap.1.cut cp.src cp.root) n (.inl cp.tip.1.1) p
    (fun _ l => nap.1.2.2 _ _ cp.tip.1.1 n l)

omit [Nonempty R] in
theorem BlockCopy.end_copy (p : Image h k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (n : mem z u) : ∃ w, Image h k z w ∧ Rest d' p₂ W₀ l₂ v k₀ w := by
  obtain ⟨_,a,r⟩ := cp.map.canonical s p
  obtain ⟨w,t,u⟩ := cp.rest s a nap n
  refine ⟨_,?_,u⟩
  rcases r with rfl|l
  · exact cp.map.origin s t
  have h := nap.1.after cp.src (cp.old cp.map.first) (nap.1.cut cp.src cp.root) l
  have q := cp.map.fixed ((cp.map.eq _ _ _).mp p).1 h
  exact (cp.map.single _ (cp.map.fixed (cp.map.coordinates t).1 h)
    (cp.map.origin s t)) ▸ q

#print axioms BlockCopy.end_copy

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
