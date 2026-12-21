import OneYTruth.WeakTR.PortRootCompare

/-! §3.2 simulation in the reverse direction. Decode the one retained private interval by its absolute pivot. Its part before the seam names the external root, and the rest is star. -/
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

def OldName (x r i y : Obj A) :=
  (Le i r ∧ y = Addr x) ∨ (mem r i ∧ y = star A)

def Represents (x r d b f : Obj A) :=
  ∀ i, Span d b i → ∀ y, AtPos f i y ↔ OldName x r i y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem spliced_names (h : Splice f g m b w) (v : Word (zero A) a f)
    (q : Locked b g) (u : Le m a) (l : Le (tag₁ A) d)
    (t : ∀ i, Span d m i → Address f i x) :
    Represents x m d b w := by
  intro i p y
  have o := p.2.ord q.1.finish
  have a₀ := l.up o p.1
  have z := o.1 _ a₀ _ (z_one A)
  rcases SetTree.Build.compare _ _ (u.ord v.finish) o with b'|b'
  · rw [h.high v q.1 u ⟨b',p.2⟩]
    have r := q.2.2 i ⟨a₀,p.2⟩
    exact ⟨fun t => .inr ⟨b',q.1.unique t r⟩,fun e =>
      (e.resolve_left (fun f => opposite (u.ord v.finish) f.1 b')).2.symm ▸ r⟩
  have k : Le i m := b'.symm.imp id Eq.symm
  rw [h.low v q.1 u ⟨z,k⟩]
  have r := t i ⟨p.1,k⟩
  exact ⟨fun t => .inl ⟨k,v.unique t r⟩,fun e =>
    (e.resolve_right (fun f => opposite (u.ord v.finish) k f.1)).2.symm ▸ r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem old_name_at (q : Represents x r d b f) (u : IsOrd b)
    (l : Le d m) (v : Le j b) (p : Span m j i) (o : IsOrd r) (t : Clip r m j r') :
    AtPos f i y ↔ OldName x r' i y := by
  have k := t.exact o p
  rw [q _ (between u l v p)]
  unfold OldName
  have a := t.valid (.inl (p.2.down (v.ord u) p.1))
  have ord := p.2.ord (v.ord u)
  have h (r) (m : IsOrd r) : mem r i ↔ ¬Le i r := by
    constructor
    · exact fun t l => opposite m l t
    intro n
    rcases SetTree.Build.compare _ _ ord m with t|t|t
    · exact (n (.inl t)).elim
    · exact (n (.inr t)).elim
    exact t
  rw [h r o,h r' (a.2.ord (v.ord u)),k]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem initial_names (h : Splice f g m b w) (v : Word (zero A) a f)
    (q : Locked b g) (u : Le m a) (n : Le (tag₁ A) m)
    (t : ∀ i, InPort i a → Address f i x) :
    Address w (tag₁ A) x ∧ Represents x m (tag₁ A) b w := by
  refine ⟨(h.low v q.1 u ⟨z_one A,n⟩).mpr (t _ ⟨z_one A,n.chain u v.finish⟩),
    spliced_names h v q u (.inr rfl) ?_⟩
  exact fun i r => t _ (between v.finish (.inl (z_one A)) u r)

#print axioms initial_names
#print axioms old_name_at
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
