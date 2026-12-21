import OneYTruth.WeakTR.PartialRows

/-! Extend the union of all earlier partial solutions by one row. Separation on D × t suffices, without collecting the earlier graphs. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Stages
variable {D R₀ : Real A} {G : Obj A}


variable {p₀ : Rule A} {Γ₀ : Set (X → Obj A)} {g u : X → Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bound_rows (D : Real A) (l : L t) (d : Relative.Binary J) :
    ∃ f, L f ∧ ∀ j, mem j (unbox A D) → ∀ x, mem x t → (Entry f j x ↔ J j x) := by
  let P (j x : Obj A) := mem j (unbox A D) ∧ mem x t ∧ J j x
  have p : Relative.Binary P := fun a b =>
    (Relative.Def.mem a (.const D.property)).and ((Relative.Def.mem b (.const l)).and (d a b))
  obtain ⟨f,h,_,u⟩ := Relative.relation p D.property l (fun _ _ k => ⟨k.1,k.2.1⟩)
  exact ⟨f,h,fun j k x r => (u _ _).trans
    ((and_iff_right k).trans (and_iff_right r))⟩

theorem next (o : Order D R₀ G) (l : L t) (d : WRel J) (e : Visible p₀)
    (c : Fits D G t J p₀) (a : mem i (unbox A D))
    (h : ∀ j, mem j (unbox A D) → Entry G j i → available D G t p₀ j) :
    available D G t p₀ i := by
  obtain ⟨f,b,q⟩ := bound_rows D l (uni_def e l o)
  have z : Prior D G t J f i := by
    intro j m r x v w
    rw [q _ m _ v]
    constructor
    · intro k
      obtain ⟨u,g,y⟩ := h j m r
      exact ⟨u,g,y,(agreement s o d c m g y _ m (.inl rfl) _ v w).mp k⟩
    rintro ⟨u,g,y,k⟩
    exact (agreement s o d c m g y _ m (.inl rfl) _ v w).mpr k
  let P (j x : Obj A) :=
    (Entry G j i ∧ Entry f j x) ∨ (j = i ∧ p₀ f i x)
  have m := D.property.down a
  have p : Relative.Binary P := by
    intro X Γ j x u v
    exact ((Relative.Def.entry (.const o.inside) u (.const m)).and
      (Relative.Def.entry (.const b) u v)).or
        ((Relative.Def.eq u (.const m)).and (e (.const b) (.const m) v))
  obtain ⟨g,u,k⟩ := bound_rows D l p
  have y (j) (m : mem j (unbox A D)) (r : UpTo G i j) (x) (v : mem x t) (w : IsReal x) :
      J j x ↔ Entry g j x := by
    rw [k _ m _ v]
    constructor
    · intro t
      rcases r with rfl|r
      · exact .inr ⟨rfl,(c _ b _ a z _ v w).mp t⟩
      exact .inl ⟨r,(z _ m r _ v w).mp t⟩
    rintro (⟨r,t⟩|⟨rfl,t⟩)
    · exact (z _ m r _ v w).mpr t
    exact (c _ b _ a z _ v w).mpr t
  refine ⟨g,u,?_⟩
  intro j m r x v w
  exact (y _ m r _ v w).symm.trans
    (c _ u _ m (fun _ b h => y _ b (.inr (o.restrict a m r b h))) _ v w)

#print axioms next

theorem localize (o : Order D R₀ G) (l : L t) (d : WRel J) (e : Visible p₀)
    (c : Fits D G t J p₀) (outside : ∀ i x, J i x → mem i (unbox A D)) :
    ∃ K, Relative.Binary K ∧ Agrees (members t) J K := by
  have p : Wide (fun j => L j ∧ available D G t p₀ j) := fun u =>
    Defined.arithmetic s (Relative.Unary.pull (P:=available D G t p₀) (exists_def e l o) u)
  have h := o.induct s (P:=fun j => L j ∧ available D G t p₀ j) p
    (fun _ a h => ⟨D.property.down a,next s o l d e c a (fun _ b r => (h _ b r).2)⟩)
  refine ⟨fun i x => mem i (unbox A D) ∧ unionOf D G t p₀ i x,?_,?_⟩
  · intro X Γ i x a b
    exact (Relative.Def.mem a (.const D.property)).and (uni_def e l o a b)
  intro i x _ v w
  constructor
  · intro k
    have a := outside _ _ k
    obtain ⟨u,g,y⟩ := (h _ a).2
    exact ⟨a,u,g,y,(agreement s o d c a g y _ a (.inl rfl) _ v w).mp k⟩
  rintro ⟨a,u,g,y,k⟩
  exact (agreement s o d c a g y _ a (.inl rfl) _ v w).mpr k

#print axioms localize
end Stages

end Inner

end OneY.WeakTR.Source
