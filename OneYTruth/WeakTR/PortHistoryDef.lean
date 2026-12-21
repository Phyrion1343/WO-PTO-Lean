import OneYTruth.WeakTR.PortHistories

/-! Real sets of admissible histories. All bounded-index tests remain low with the original game as a class parameter. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

theorem present_def (a : Shown B Γ p) (b : Shown B Γ q) :
    Defined B Γ (fun z => Present (p z) (q z)) := by
  refine exObj s ?_
  intro Y Δ π m x h
  exact Defined.arithmetic s ((a.comp (m.ground B)).entry (b.comp (m.ground B)) h)

theorem equal_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => EqualBelow (p z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m j y
  refine (Defined.arithmetic s (y.mem (c.comp (m.ground B)))).imp (allObj s ?_)
  intro T Θ ρ n x w
  let z := y.comp (n.ground B)
  let d := (m.trans n).ground B
  exact Defined.arithmetic s (((a.comp d).entry z w).imp ((b.comp d).entry z w))

theorem later_def (a : Shown B Γ p) (b : Shown B Γ q) :
    Defined B Γ (fun z => Later (p z) (q z)) := by
  refine (Defined.arithmetic s (a.mem b)).and (allObj s ?_)
  intro Y Δ π m i t
  let c := a.comp (m.ground B)
  exact Defined.arithmetic s ((t.mem (b.comp (m.ground B))).imp ((t.mem c).or (t.eq c)))

theorem legal_def (d : Obj A) (k : WRel J) : Wide (Legal J d) := by
  intro X Γ f a
  refine (Defined.arithmetic s ((Expr.const _ d).functionTo a)).and
    ((allObj s ?_).and (exObj s ?_))
  · intro Y Δ π m i b
    refine allObj s ?_
    intro Z Θ ρ n j c
    refine allObj s ?_
    intro W Λ σ r x e
    refine allObj s ?_
    intro T Ξ τ h y l
    let u := (r.trans h).ground B
    let v := b.comp ((n.trans (r.trans h)).ground B)
    let z := a.comp ((m.trans (n.trans (r.trans h))).ground B)
    let t := e.comp (h.ground B)
    exact (later_def s v (c.comp u)).imp ((Defined.arithmetic s (z.entry v t)).imp
      ((Defined.arithmetic s (z.entry (c.comp u) l)).imp (k t l)))
  intro Y Δ π m x b
  exact (Defined.arithmetic s ((a.comp (m.ground B)).entry (.const _ (zero A)) b)).and
    (Bad.wide s (J:=J) k b).neg

theorem histories (d : Obj A) (k : WRel J) :
    ∃ b, ∀ f, mem f b ↔ Legal J d f := by
  obtain ⟨t,u,_,_⟩ := SetTree.domain d
  obtain ⟨b,e⟩ := Wide.separate s (P:=Legal J d) (legal_def s d k) t
  exact ⟨b,fun f => (e _).trans (and_iff_right_of_imp (fun g => (u _).mpr g.1))⟩

#print axioms histories
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
