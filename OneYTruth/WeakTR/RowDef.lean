import OneYTruth.WeakTR.RowAdvance

/-! Definability of the rank certificate is uniform in all numeric parameters, including the copy number. -/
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

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

namespace Rows

variable {W₀ : X → Obj A → Obj A → Obj A → Prop}
def Triples (B : Structure N R O) {A : Numbers B} (Γ : Ctx N R O X)
    (W₀ : X → Obj A → Obj A → Obj A → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Ctx N R O Y⦄ ⦃π : Y → X⦄ ⦃i x y : Y → Obj A⦄,
    Map Δ Γ π → Shown B Δ i → Shown B Δ x → Shown B Δ y →
      Defined B Δ (fun z => W₀ (π z) (i z) (x z) (y z))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Triples.comp (w : Triples B Γ W₀) (m : Map Δ Γ π) :
    Triples B Δ (fun z => W₀ (π z)) :=
  by
    intro Z Θ ρ i x y n
    exact w (m.trans n)

theorem shows_def (a : Triples B Γ W₀) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => Shows s (W₀ z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m i h
  refine allObj s ?_
  intro Z Θ ρ n x j
  refine allObj s ?_
  intro T Ξ σ k y t
  let m' := ((m.trans n).trans k)
  let r := m'.ground B
  let f := h.comp ((n.trans k).ground B)
  let v := j.comp (k.ground B)
  refine (a m' f v t).imp (exObj s ?_)
  intro W Ψ τ e x' h'
  refine exObj s ?_
  intro D Ω υ z y' j'
  let g := (e.trans z).ground B
  let h₀ := h'.comp (z.ground B)
  let d₀ := (b.comp r).comp g
  let l₀ := (c.comp r).comp g
  exact (label_def s d₀ l₀ (v.comp g) h₀).and ((label_def s d₀ l₀ (t.comp g) j').and
    ((language s A).edge_def s (f.comp g) h₀ j'))

theorem cost_def (a : Triples B Γ W₀) (c : Shown B Γ l) (d : Shown B Γ v₁) :
    Defined B Γ (fun z => Cost s (W₀ z) (l z) (v₁ z)) := by
  refine (Defined.arithmetic s d.ordinal).and (exObj s ?_)
  intro Y Δ π m k h
  refine exObj s ?_
  intro Z Θ ρ n g j
  let r := (m.trans n).ground B
  let v := h.comp (n.ground B)
  let w := d.comp r
  exact (succ_set_def s (c.comp r) v).and ((total_def s v j w).and
    ((label_def s j w (c.comp r) w).and ((respects_def s v j w).and
      ((floor_def s v j w (.const _ (omega A))).and (shows_def s (a.comp (m.trans n)) j w)))))

#print axioms cost_def

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
