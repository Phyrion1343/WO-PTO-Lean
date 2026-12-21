import OneYTruth.WeakTR.PortShortening

/-! A low formula for the two ordinal lengths in the sealing induction. The witness to a length is a set, so the formula has no class quantifiers. -/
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

namespace Lengths
variable {a' b' c' i' j' k' t' g' d' : Obj A} {α β γ δ : X → Obj A}

def Enumerates (d g t : Obj A) := Graph.Surj (SetTree.V A) g d t ∧
    ∀ x i, lookup g x i → ∀ j, mem j i ↔ ∃ y, mem y d ∧ mem y x ∧ lookup g y j

theorem enumerates_def (u : Shown B Γ p) (v : Shown B Γ q) (w : Shown B Γ l) :
    Defined B Γ (fun x => Enumerates (p x) (q x) (l x)) := by
  refine (Defined.arithmetic s (v.surj u w)).and (allObj s ?_)
  intro Y Δ π m x b
  refine allObj s ?_
  intro Z Θ ρ n i a
  let r := m.trans n
  let k := b.comp (n.ground B)
  refine (Defined.arithmetic s ((v.comp (r.ground B)).entry k a)).imp (allObj s ?_)
  intro T Ξ σ h j d
  refine (Defined.arithmetic s (d.mem (a.comp (h.ground B)))).iff (exObj s ?_)
  intro W Λ τ e y g
  let z := (r.trans (h.trans e)).ground B
  exact Defined.arithmetic s ((g.mem (u.comp z)).and
    ((g.mem (k.comp ((h.trans e).ground B))).and ((v.comp z).entry g (d.comp (e.ground B)))))

theorem cuts_def (u : Shown B Γ p) (v : Shown B Γ q) (w : Shown B Γ l) :
    Defined B Γ (fun z => Cuts (p z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m i b
  let r := m.ground B
  let y := v.comp r
  exact Defined.arithmetic s ((b.mem (w.comp r)).iff
    (((u.comp r).mem b).and ((b.mem y).or (b.eq y))))

theorem length_def (u : Shown B Γ p) (v : Shown B Γ q) (w : Shown B Γ l) :
    Defined B Γ (fun z => Length (p z) (q z) (l z)) := by
  have y : Defined B Γ (fun z => ∃ d g, Cuts (p z) (q z) d ∧ Enumerates d g (l z)) := by
    refine exObj s ?_
    intro Y Δ π m d h
    refine exObj s ?_
    intro Z Θ ρ n g k
    let r := (m.trans n).ground B
    let x := h.comp (n.ground B)
    exact (cuts_def s (u.comp r) (v.comp r) x).and (enumerates_def s x k (w.comp r))
  refine y.congr fun z => ⟨?_,?_⟩
  · rintro ⟨d,g,k,⟨o,v⟩,l⟩
    exact ⟨d,g,k,o,v,l⟩
  rintro ⟨d,g,k,h⟩
  exact ⟨d,g,k,⟨h.domain,h.onto⟩,h.predecessors⟩
#print axioms length_def
end Lengths
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
