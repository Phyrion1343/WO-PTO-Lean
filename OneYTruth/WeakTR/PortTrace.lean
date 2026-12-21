import OneYTruth.WeakTR.PortHeatCompare

/-! §1.2. Reachability in a coded forest, including internally finite paths of nonstandard length. Only the real edges enter a positive chain. -/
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

def ClosedUnder (K : Class₂ A) (z : Obj A) :=
  ∀ x y, mem x z → K x y → mem y z

def Trace (K : Class₂ A) (x y : Obj A) :=
  ∀ z, mem x z → ClosedUnder K z → mem y z

def Internal (D : Class₂ A) (d : Obj A) :=
  ∀ x y, mem x d → D x y → mem y d

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.refl (K : Class₂ A) (x : Obj A) : Trace K x x :=
  fun _ h _ => h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.edge (h : K x y) : Trace K x y :=
  fun _ l p => p _ _ l h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.trans (h : Trace K x y) (v : Trace K y z) : Trace K x z :=
  fun _ a w => v _ (h _ a w) w

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.inside (h : Trace K x y) (l : mem x d) (p : Internal K d) :
    mem y d := h d l p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.mono (h : Trace K x y) (v : ∀ i j, K i j → J i j) :
    Trace J x y :=
  fun _ l p => h _ l (fun i j e w => p _ _ e (v i j w))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Trace.congr (h : ∀ i j, K i j ↔ J i j) : Trace K x y ↔ Trace J x y :=
  ⟨fun v => v.mono (fun i j => (h i j).mp),fun v => v.mono (fun i j => (h i j).mpr)⟩

theorem trace_low (l : WRel K) : WRel (Trace K) := by
  intro X Γ x y u v
  refine allObj s ?_
  intro Y Δ π m z p
  refine (Defined.arithmetic s ((u.comp (m.ground B)).mem p)).imp
    (Defined.imp (allObj s ?_) (Defined.arithmetic s ((v.comp (m.ground B)).mem p)))
  intro Z Θ ρ r a h
  refine allObj s ?_
  intro U Λ τ q b k
  let a₀ := h.comp (q.ground B)
  let z₀ := p.comp ((r.trans q).ground B)
  exact (Defined.arithmetic s (a₀.mem z₀)).imp ((l a₀ k).imp (Defined.arithmetic s (k.mem z₀)))

omit [Nonempty R] in
theorem Trace.induct (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (w : Wide S) (b : S x) (step : ∀ u v, mem u d → K u v → S u → S v) : S y := by
  obtain ⟨q,v⟩ := Wide.separate s (P:=S) w d
  apply ((v _).mp (h q ((v _).mpr ⟨l,b⟩) ?_)).2
  intro i j e k
  obtain ⟨r,t⟩ := (v _).mp e
  exact (v _).mpr ⟨p _ _ r k,step _ _ r k t⟩

theorem Trace.first (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (w : WRel K) : x = y ∨ ∃ v, K x v ∧ Trace K v y := by
  let Q (z : Obj A) := x = z ∨ ∃ v, K x v ∧ Trace K v z
  have v : Wide Q := by
    intro X Γ z a
    refine (Defined.arithmetic s ((Expr.const _ x).eq a)).or (exObj s ?_)
    intro Y Δ π m u b
    exact (w (.const _ x) b).and (trace_low s w b (a.comp (m.ground B)))
  refine h.induct s (S:=Q) p l v (.inl rfl) ?_
  rintro i j _ e (rfl|⟨v,r,t⟩)
  · exact .inr ⟨_,e,.refl _ _⟩
  exact .inr ⟨_,r,t.trans (.edge e)⟩

#print axioms Trace.first
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
