import OneYTruth.WeakTR.PortTrace

/-! Real paths stop at their stated endpoint. A later outgoing edge from that endpoint, in particular a seam, does not need to be copied. -/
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

omit [Nonempty R] in
theorem Trace.le (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (o : IsOrd x) (back : ∀ i j, mem i d → K i j → mem j i) : Le y x := by
  refine h.induct s (S:=fun v => Le v x) p l (fun v => le_def s v (.const _ _)) (.inr rfl) ?_
  exact fun i j m w v => .inl (v.down o (back i j m w))

theorem Trace.tail (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (w : WRel K) (k : Single K) (v : K x z) (n : x ≠ y) : Trace K z y := by
  obtain ⟨u,t,r⟩ := (h.first s p l w).resolve_left n
  exact k t v ▸ r

theorem Trace.through (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (w : WRel K) (v : Wide S) (a : S x)
    (step : ∀ i j, mem i d → K i j → Trace K i y → i ≠ y → S i → S j) : S y := by
  let Q (i : Obj A) := Trace K i y → S i ∨ S y
  have g : Wide Q := by
    intro X Γ i b
    exact (trace_low s w b (.const _ _)).imp ((v b).or (v (.const _ _)))
  suffices Q y from (this (.refl _ _)).elim id id
  refine h.induct s (S:=Q) p l g (fun _ => .inl a) ?_
  intro i j m q t r
  have e := (Trace.edge q).trans r
  rcases t e with u|u
  · by_cases eq : i = y
    · exact .inr (eq ▸ u)
    exact .inl (step i j m q e eq u)
  exact .inr u

theorem Trace.lift (h : Trace K x y) (p : Internal K d) (l : mem x d)
    (w : WRel K) (n : WRel D) (r : WRel J) (u : Single D)
    (a : D x x') (b : D y y')
    (step : ∀ i j v, mem i d → K i j → Trace K i y → i ≠ y → D i v →
      ∃ z, D j z ∧ Trace J v z) : Trace J x' y' := by
  let Q (i : Obj A) := ∃ v, D i v ∧ Trace J x' v
  have g : Wide Q := by
    intro X Γ i b
    refine exObj s ?_
    intro Y Δ π m v k
    exact (n (b.comp (m.ground B)) k).and (trace_low s r (.const _ _) k)
  have v : Q y := by
    refine h.through s (S:=Q) p l w g ⟨_,a,.refl _ _⟩ ?_
    rintro i j m k f z ⟨v,c,y⟩
    obtain ⟨t,q,r⟩ := step i j v m k f z c
    exact ⟨_,q,y.trans r⟩
  obtain ⟨_,q,t⟩ := v
  exact u q b ▸ t

#print axioms Trace.lift
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
