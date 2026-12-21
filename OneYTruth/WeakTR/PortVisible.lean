import OneYTruth.WeakTR.PortFocus

/-! The actual last position of a marked preorder forest. -/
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

def Bare (d p l u : Obj A) :=
  Register.Later u d ∧ ∀ i, Trace (lookup p) u i → MarkAt l i (zero A)

def Exposed (d p l x m : Obj A) :=
  (∃ u, Register.Later u d ∧ Trace (lookup p) u x) ∧ MarkAt l x m ∧ mem (zero A) m ∧
    ∀ i, Trace (lookup p) x i → i ≠ x → MarkAt l i (zero A)

def MarkedBy (d l b : Obj A) :=
  IsOrd b ∧ mem (zero A) b ∧ ∀ i m, mem i d → MarkAt l i m → mem m b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bare.empty (p : Bare d p₀ l₀ u) : MarkAt l₀ u (zero A) :=
  p.2 _ (.refl _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bare.parent (p : Bare d p₀ l₀ u) (v : lookup p₀ u x) : MarkAt l₀ x (zero A) :=
  p.2 _ (.edge v)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bare.unique (p : Bare d p₀ l₀ u) (q : Bare d p₀ l₀ v) : u = v :=
  before_eq p.1 q.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bare.not_exposed (p : Bare d p₀ l₀ u) (o : Frame d p₀ f l₀) :
    ¬ Exposed d p₀ l₀ x m := by
  rintro ⟨⟨_,n,k⟩,w,l,_⟩
  obtain rfl := before_eq p.1 n
  exact SetTree.irrefl _ ((w.unique o.data.single (p.2 _ k)) ▸ l)

variable (frm : Frame d p₀ f l₀)
include frm

theorem Exposed.covers (q : Exposed d p₀ l₀ x m) (n : mem i d) (a : Le x i) :
    Trace (lookup p₀) i x := by
  obtain ⟨⟨_,b,l⟩,_⟩ := q
  exact frm.tree.trace_interval s b.1 l (b.2 _ n) a

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exposed.inside (q : Exposed d p₀ l₀ x m) : mem x d := by
  obtain ⟨⟨_,b,l⟩,_⟩ := q
  exact l.inside b.1 frm.tree.inside

theorem Exposed.separate (q : Exposed d p₀ l₀ x m) (r : Exposed d p₀ l₀ y k) :
    ¬ mem x y := by
  intro n
  have h := q.covers s frm (r.inside frm) (.inl n)
  have l := r.2.2.2 _ h (fun e => SetTree.irrefl _ (e ▸ n))
  exact SetTree.irrefl _ ((q.2.1.unique frm.data.single l) ▸ q.2.2.1)

theorem Exposed.unique (q : Exposed d p₀ l₀ x m) (r : Exposed d p₀ l₀ y k) :
    x = y ∧ m = k := by
  rcases SetTree.Build.compare _ _ (member_ord frm.tree.ord (q.inside frm))
    (member_ord frm.tree.ord (r.inside frm)) with l|l|l
  · exact (q.separate s frm r l).elim
  · subst y
    exact ⟨rfl,q.2.1.unique frm.data.single r.2.1⟩
  exact (r.separate s frm q l).elim

#print axioms Exposed.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
