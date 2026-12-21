import OneYTruth.WeakTR.FiniteFold

/-! Iterate over any finite product of number intervals. No external finiteness assumption on the intervals. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

def Grid (d : Obj A) := ∀ (J : Class₂ A), WRel J → ∀ b,
  FiniteFibres J d b → ∀ x, mem x b →
    ∃ z, mem z b ∧ ∀ u, mem u z ↔ mem u x ∨ ∃ i, mem i d ∧ J i u

def Cross (x y z : Obj A) := ∀ t, mem t z ↔ ∃ i j, mem i x ∧ mem j y ∧ pair i j = t

theorem cross (x y : Obj A) : ∃ z, Cross x y z := by
  obtain ⟨w,k⟩ := SetTree.product_bound x y
  let P (t : Obj A) := ∃ i j, mem i x ∧ mem j y ∧ pair i j = t
  have p : Wide P := by
    intro X Γ z a
    refine exObj s ?_
    intro Y Δ π m i c
    refine exObj s ?_
    intro Z Θ ρ n j e
    let u := c.comp (n.ground B)
    exact (Defined.arithmetic s (u.mem (.const _ x))).and
      ((Defined.arithmetic s (e.mem (.const _ y))).and
        (Defined.arithmetic s ((u.pair e).eq (a.comp ((m.trans n).ground B)))))
  obtain ⟨z,t⟩ := Wide.separate s (P:=P) p w
  refine ⟨z,fun u => (t _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,l,r,rfl⟩
  exact k i j l r

theorem Grid.interval (A : Numbers B) (n : N) : Grid (num A n) :=
  fun J h _ v _ m => bind_many s (J:=J) n h v m

theorem Grid.cross (a : Grid x) (c : Grid y) (p : Cross x y z) : Grid z := by
  intro J h b l w m
  let K (i t : Obj A) := ∃ j, mem j y ∧ J (pair i j) t
  have k : WRel K := by
    intro X Γ i t u v
    refine exObj s ?_
    intro Y Δ π f j r
    let g := f.ground B
    exact (Defined.arithmetic s (r.mem (.const _ y))).and (h ((u.comp g).pair r) (v.comp g))
  have e : FiniteFibres K x b := by
    intro i v r q
    exact c (fun j => J (pair i j)) (fun j t => h ((Expr.const _ i).pair j) t) b
      (fun j t => l _ ((p _).mpr ⟨i,j,v,t,rfl⟩)) r q
  obtain ⟨f,r,t⟩ := a K k b e w m
  refine ⟨f,r,fun v => (t v).trans (or_congr Iff.rfl ?_)⟩
  constructor
  · rintro ⟨i,u,j,w,h⟩
    exact ⟨_,(p _).mpr ⟨_,_,u,w,rfl⟩,h⟩
  rintro ⟨u,w,h⟩
  obtain ⟨i,j,v,t,rfl⟩ := (p _).mp w
  exact ⟨i,v,j,t,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Grid.empty (a : Grid d) (c : SetTree.Closed b) (u : WRel J)
    (h : ∀ y, mem y d → ∀ z, J y z → mem z b)
    (un : ∀ y, mem y d → ∀ u v, J y u → J y v → u = v) :
    ∃ z, mem z b ∧ UnionFamily J d z := by
  obtain ⟨z,m,p⟩ := a J u b (fibres c h un) _ c.empty
  exact ⟨z,m,fun j => (p _).trans (or_iff_right (SetTree.zero A j))⟩

#print axioms Grid.cross
end Local
end Countable
end Inner

end OneY.WeakTR.Source
