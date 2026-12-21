import OneYTruth.WeakTR.ParametersAt

/-! Internal finite domains. Closure under adjoining an element suffices for products and arbitrary definable subfamilies, even when lengths are nonstandard. -/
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

/-- Each definable subset belongs to every closed set containing all its elements. -/
def Short (d : Obj A) :=
  ∀ b, SetTree.Closed b → ∀ z, Includes z d → Includes z b → mem z b

theorem number_short (A : Numbers B) (n : N) : Short (num A n) := by
  intro b h
  let P (i : N) := ∀ z, Includes z (num A i) → Includes z b → mem z b
  have p : Defined B (one N R O) P := by
    refine allObj s ?_
    intro Y Δ π m y k
    let t : Shown B Δ (fun y => num A (π y)) := Expr.num A (m.num (show Term (one N R O).num id from .inl rfl))
    exact (includes_def s k t).imp ((includes_def s k (.const _ b)).imp
      (Defined.arithmetic s (k.mem (.const _ b))))
  refine numInd s A (p:=P) p ?_ ?_ n
  · intro z l _
    have e : z = num A A.raw.zero := SetTree.ext fun x =>
      iff_of_false (fun v => SetTree.zero _ _ (l _ v)) (SetTree.zero _ _)
    exact e.symm ▸ h.empty
  intro i ih z l r
  have v : Wide (fun x => mem x (num A i)) :=
    fun t => Defined.arithmetic s (t.mem (.const _ _))
  obtain ⟨y,u⟩ := Wide.separate s (P:=fun x => mem x (num A i)) v z
  have a := ih y (fun _ e => ((u _).mp e).2) (fun _ e => r _ ((u _).mp e).1)
  by_cases c : mem (num A i) z
  · obtain ⟨x,t,g⟩ := h.add _ _ a (r _ c)
    have e : x = z := by
      apply SetTree.ext
      intro k
      rw [g,u]
      exact ⟨fun y => y.elim And.left (fun v => v.symm ▸ c),fun y =>
        ((SetTree.successor _ _ _).mp (l _ y)).imp (fun q => ⟨y,q⟩) id⟩
    exact e ▸ t
  have e : z = y := by
    apply SetTree.ext
    intro k
    rw [u]
    exact ⟨fun p => ⟨p,((SetTree.successor _ _ _).mp (l _ p)).resolve_right
      (fun t => c (t ▸ p))⟩,And.left⟩
  exact e.symm ▸ a

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Short.sub (k : Short d) (l : Includes x d) : Short x :=
  fun b h z t => k b h z (fun u m => l u (t u m))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Short.parameter (k : Short d) (l : ∀ x, mem x d → Param i x) : Param i d :=
  fun b h e => k b h d (fun _ m => m) (fun x m => l x m b h e)

#print axioms number_short
end Local
end Countable
end Inner

end OneY.WeakTR.Source
