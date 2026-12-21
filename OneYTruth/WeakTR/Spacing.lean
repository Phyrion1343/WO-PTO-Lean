import OneYTruth.WeakTR.ObjectRecursion

/-! A replacement for ordinal exponentiation in the ticket calculation. A boundary of level i is closed strictly under every lower level. The operator at i takes the next such boundary. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Spacing
abbrev IsOrd (x : Obj A) := SetTree.Build.Ord x
variable {D T U' : Obj A} {op : Class₂ A}

def ClosedAt (op : Class₂ A) (i y : Obj A) :=
  ∀ j, mem j i → ∀ x, mem x y → ∃ v, mem v y ∧ op j (pair x v)

def Next (op : Class₂ A) (i x y : Obj A) :=
  IsOrd y ∧ mem x y ∧ ClosedAt op i y ∧
    ∀ z, mem z y → mem x z → ¬ClosedAt op i z

def step : Clause A := fun op i z =>
  ∃ x y, pair x y = z ∧ Next op i x y

variable {G : X → Class₂ A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem reindex (e : Family B Γ G) (m : Map Δ Γ π) :
    Family B Δ (G ∘ π) := fun n => e (m.trans n)

theorem closed_def (e : Family B Γ G) (l : Shown B Γ p) (k : Shown B Γ q) :
    Defined B Γ (fun u => ClosedAt (G u) (p u) (q u)) := by
  refine allObj s ?_
  intro Y Δ π m j c
  refine (Defined.arithmetic s (c.mem (l.comp (m.ground B)))).imp (allObj s ?_)
  intro Z Θ ρ n x b
  refine (Defined.arithmetic s (b.mem (k.comp ((m.trans n).ground B)))).imp (exObj s ?_)
  intro T Ξ σ o v a
  let w := (m.trans n).trans o
  exact (Defined.arithmetic s (a.mem (k.comp (w.ground B)))).and
    (e w (c.comp ((n.trans o).ground B)) ((b.comp (o.ground B)).pair a))

theorem next_def (e : Family B Γ G) (a : Shown B Γ l)
    (b : Shown B Γ p) (c : Shown B Γ q) :
    Defined B Γ (fun u => Next (G u) (l u) (p u) (q u)) := by
  refine (Defined.arithmetic s c.ordinal).and ((Defined.arithmetic s (b.mem c)).and
    ((closed_def s (G:=G) e a c).and (allObj s ?_)))
  intro Y Δ π m z r
  exact (Defined.arithmetic s (r.mem (c.comp (m.ground B)))).imp
    ((Defined.arithmetic s ((b.comp (m.ground B)).mem r)).imp
      (closed_def s (G:=G ∘ π) (reindex (G:=G) e m) (a.comp (m.ground B)) r).neg)

theorem low (A : Numbers B) : LowClause (step (A:=A)) := by
  intro X Γ G i z e a b
  refine exObj s ?_
  intro Y Δ π m x k
  refine exObj s ?_
  intro Z Θ ρ n y c
  let u := k.comp (n.ground B)
  exact (Defined.arithmetic s ((u.pair c).eq (b.comp ((m.trans n).ground B)))).and
    (next_def s (G:=G ∘ (π ∘ ρ)) (reindex (G:=G) e (m.trans n))
      (a.comp ((m.trans n).ground B)) u c)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem restrict (op : Class₂ A) (i x y : Obj A) :
    step (prior op i) i (pair x y) ↔ Next op i x y := by
  have eq (z) : ClosedAt (prior op i) i z ↔ ClosedAt op i z := by
    constructor
    · intro h j l u t
      obtain ⟨v,m,_,a⟩ := h _ l _ t
      exact ⟨v,m,a⟩
    intro h j l u t
    obtain ⟨v,m,a⟩ := h _ l _ t
    exact ⟨v,m,l,a⟩
  constructor
  · rintro ⟨x',y',e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_split e
    simpa only [Next,eq] using h
  intro h
  exact ⟨x,y,rfl,by simpa only [Next,eq] using h⟩

#print axioms low
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
