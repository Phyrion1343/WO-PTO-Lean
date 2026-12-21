import OneYTruth.WeakTR.TermGraph

/-! A dummy first column assigns a rank even to the empty word. Every genuine parent occupies a charged triple at successor indices. -/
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

open Script.Internal
variable (H₀ : ModelOf numberTruth B.test B.sets)
variable {n₁ n₂ n₃ n₄ : X → N} {m : ℕ}
set_option maxHeartbeats 1400000

abbrev RelN (N : Type) := N → N → N → Prop
def plot (A : Numbers B) (u : N) (E : RelN N) (i x y : Obj A) :=
  ∃ r a b, num A r = i ∧ num A (A.raw.S a) = x ∧ num A (A.raw.S b) = y ∧
    B.test lessIndex b u ∧ E r b a

def Compute (B : Structure N R O) (Γ : Ctx N R O X) (W : X → RelN N) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Ctx N R O Y⦄ ⦃π : Y → X⦄ ⦃i x y : Y → N⦄, Map Δ Γ π →
    Known B Δ i → Known B Δ x → Known B Δ y →
      Defined B Δ (fun z => W (π z) (i z) (x z) (y z))

theorem Known.num_eq (a : Known B Γ n) (b : Shown B Γ p) :
    Defined B Γ (fun z => num A (n z) = p z) := by
  refine a.use (P:=fun z j => num A j = p z) ?_
  intro Y Δ π j k t
  exact Defined.arithmetic s ((Expr.num A t).eq (b.comp (k.ground B)))

variable {E : X → RelN N}

theorem plot_def (A : Numbers B) (d : Known B Γ n) (e : Compute B Γ E) :
    Triples B Γ (fun z => plot A (n z) (E z)) := by
  intro Y Δ π i x y g a b c
  refine Defined.exN ?_
  intro Z Θ ρ k r t
  refine Defined.exN ?_
  intro S Λ τ l j f
  refine Defined.exN ?_
  intro D Ξ σ h z u
  let v := (k.trans l).trans h
  let R := plain s (Γ:=Ξ) ((l.trans h).num t)
  let P := plain s (Γ:=Ξ) (h.num f)
  let Q := plain s (Γ:=Ξ) u
  let m := g.trans v
  exact (R.num_eq s (a.comp (v.ground B))).and
    (((P.succ A).num_eq s (b.comp (v.ground B))).and
      (((Q.succ A).num_eq s (c.comp (v.ground B))).and
        ((Q.test (d.comp m) lessIndex).and (e m R Q P))))

include H₀ in
omit s [Nonempty R] [Nonempty O] in
theorem plot_shape (u : N) (D : RelN N)
    (r : ∀ i y x, B.test lessIndex y u → D i y x → B.test lessIndex x y ∧ B.test lessIndex i y) :
    DiagramAt (num A u) (plot A u D) := by
  refine ⟨numeral_ord _ _,?_⟩
  rintro _ _ _ ⟨i,x,y,rfl,rfl,rfl,l,t⟩
  obtain ⟨b,c⟩ := r i y x l t
  refine ⟨(SetTree.lt_num _ _ _).mpr (A.linear.trans _ _ _ c l),
    (SetTree.lt_num _ _ _).mpr ((lift_lt H₀ A _ _).mpr b),?_⟩
  exact (SetTree.successor A _ _).mp ((SetTree.lt_num _ _ _).mpr ((lift_lt H₀ A _ _).mpr l))

def actual (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (i : N) :=
  plot A ((widthNo h m).app i) (Parent A m i)

def virtual (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (i n : N) :=
  plot A (A.raw.S ((stopNo h m).eval A i n)) (Leg A m i n)

#print axioms plot_def
#print axioms plot_shape

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
