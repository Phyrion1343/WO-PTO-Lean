import OneYTruth.WeakTR.FrameOrder
import OneYTruth.WeakTR.RowDef
import OneYTruth.WeakTR.PaidTails

/-! Elementary closure rules for evaluated number terms in low formulas. -/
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

def Known (B : Structure N R O) (Γ : Ctx N R O X) (n : X → N) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Ctx N R O Y⦄ ⦃π : Y → X⦄ ⦃j : Y → N⦄, Map Δ Γ π → Term Δ.num j →
    Defined B Δ (fun z => n (π z) = j z)

omit [Nonempty N] in
theorem plain (a : Term Γ.num n) : Known B Γ n := by
  intro Y Δ π j k t
  exact Defined.eqN s (k.num a) t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Known.comp (a : Known B Γ n) (g : Map Δ Γ π) : Known B Δ (fun z => n (π z)) := by
  intro Z Θ ρ j k t
  exact a (g.trans k) t

omit s [Nonempty R] [Nonempty O] in
theorem Known.use (a : Known B Γ n) {P : X → N → Prop}
    (r : ∀ ⦃Y : Type⦄ ⦃Δ : Ctx N R O Y⦄ ⦃π : Y → X⦄ ⦃j : Y → N⦄, Map Δ Γ π → Term Δ.num j →
      Defined B Δ (fun z => P (π z) (j z))) :
    Defined B Γ (fun z => P z (n z)) := by
  have p : Defined B Γ (fun z => ∃ j, n z = j ∧ P z j) := by
    refine Defined.exN ?_
    intro Y Δ π d j t
    exact (a d t).and (r d t)
  exact p.congr (fun _ => by simp)

omit s in
theorem Known.test (a : Known B Γ n) (b : Known B Γ o) (i : ℕ) :
    Defined B Γ (fun z => B.test i (n z) (o z)) := by
  refine a.use (P:=fun z j => B.test i j (o z)) ?_
  intro Y Δ π j k t
  refine (b.comp k).use (P:=fun z l => B.test i (j z) l) ?_
  intro Z Θ ρ l r u
  exact Defined.test i (r.num t) u

omit s in
theorem Known.pair (A : Numbers B) (a : Known B Γ n) (b : Known B Γ o) :
    Known B Γ (fun z => A.raw.pair (n z) (o z)) := by
  intro Y Δ π j k t
  refine (a.comp k).use (P:=fun z l => A.raw.pair l (o (π z)) = j z) ?_
  intro Z Θ ρ l r u
  refine (b.comp (k.trans r)).use (P:=fun z v => A.raw.pair (l z) v = j (ρ z)) ?_
  intro S Λ τ v d g
  let y := (r.trans d).num t
  refine ((Defined.test Raw.fstIndex y (d.num u)).and (Defined.test Raw.sndIndex y g)).congr ?_
  intro z
  simp only [A.raw.fst_graph,A.raw.snd_graph,Function.comp_apply]
  constructor
  · rintro ⟨f,h⟩
    rw [f,h,A.raw.pair_unpair]
  intro e
  rw [← e,A.raw.left_pair,A.raw.right_pair]
  trivial

omit s in
theorem Known.succ (A : Numbers B) (a : Known B Γ n) :
    Known B Γ (fun z => A.raw.S (n z)) := by
  intro Y Δ π j k t
  refine (a.comp k).use (P:=fun z l => A.raw.S l = j z) ?_
  intro Z Θ ρ l r u
  exact (Defined.test Raw.succIndex u (r.num t)).congr (fun _ => by rw [A.raw.succ_graph,eq_comm]; rfl)

omit s in
theorem Known.apply {g : ℕ → ℕ} (a : Known B Γ n) (v : Fn B g) :
    Known B Γ (fun z => v.app (n z)) := by
  intro Y Δ π j k t
  refine (a.comp k).use (P:=fun z l => v.app l = j z) ?_
  intro Z Θ ρ l r u
  exact v.defines u (r.num t)

#print axioms Known.pair

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
