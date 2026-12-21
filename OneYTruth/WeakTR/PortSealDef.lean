import OneYTruth.WeakTR.PortSeams

/-! The sealing measure and the domain of the induction are defined using only sets and the given class parameters. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

omit [Nonempty N] [Nonempty R] in
theorem le_def (u : Shown B Γ p) (v : Shown B Γ q) :
    Defined B Γ (fun z => Le (p z) (q z)) :=
  Defined.arithmetic s ((u.mem v).or (u.eq v))

omit [Nonempty N] [Nonempty R] in
theorem word_def (b : Obj A) (u : Shown B Γ p) (v : Shown B Γ q) (w : Shown B Γ l) :
    Defined B Γ (fun z => WordAt b (p z) (q z) (l z)) :=
  (Defined.arithmetic s (Expr.const _ b).ordinal).and
    ((Defined.arithmetic s ((Expr.const _ (zero A)).mem u)).and
      ((le_def s u v).and ((le_def s v w).and (le_def s w (.const _ b)))))

theorem measure_def (u : Shown B Γ p) (v : Shown B Γ q) (w : Shown B Γ l)
    (a : Shown B Γ α) (b : Shown B Γ β) :
    Defined B Γ (fun z => Measure (p z) (q z) (l z) (α z) (β z)) :=
  (length_def s u v a).and (length_def s v w b)

noncomputable def triple (d r e : Obj A) := pair d (pair r e)
def Cost (x y : Obj A) :=
  ∃ d r e i j, x = triple d r e ∧ y = pair i j ∧ Measure d r e i j

theorem cost_def (A : Numbers B) : WRel (Cost (A:=A)) := by
  intro X Γ x y u v
  refine exObj s ?_
  intro Y Δ π m d l
  refine exObj s ?_
  intro Z Θ ρ n r f
  refine exObj s ?_
  intro T Ξ σ k e h
  refine exObj s ?_
  intro W Λ τ p i g
  refine exObj s ?_
  intro D Ψ μ a j t
  let w := p.trans a
  let c := k.trans w
  let y := n.trans c
  let z := (m.trans y).ground B
  let u₀ := l.comp (y.ground B)
  let v₀ := f.comp (c.ground B)
  let w₀ := h.comp (w.ground B)
  let i₀ := g.comp (a.ground B)
  exact (Defined.arithmetic s ((u.comp z).eq (u₀.pair (v₀.pair w₀)))).and
    ((Defined.arithmetic s ((v.comp z).eq (i₀.pair t))).and
      (measure_def s u₀ v₀ w₀ i₀ t))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem triple_inj (h : triple d r e = triple m r' e') :
    d = m ∧ r = r' ∧ e = e' := ⟨(pair_split h).1,pair_split (pair_split h).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem cost_iff : Cost (triple d r e) (pair i j) ↔ Measure d r e i j := by
  refine ⟨?_,fun h => ⟨_,_,_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨_,_,_,_,_,u,v,t⟩
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj u
  obtain ⟨rfl,rfl⟩ := pair_split v
  exact t

#print axioms cost_def
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
