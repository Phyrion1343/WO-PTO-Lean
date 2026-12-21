import OneYTruth.WeakTR.NumberValue

/-! The native projection of the inserted interval interprets a definable strictly increasing shift on the internal number line. -/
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

theorem projected (A : Numbers B) (d u : N) :
    ∃ P₀, MapDef P₀ ∧ ∀ i, P₀ (num A i) = num A (project H₀ A d u i) := by
  refine as_map s (b₀:=fun i => num A (project H₀ A d u i)) (of_graph s ?_)
  intro X Γ i x h r
  have p := plain s (Γ:=Γ) (Term.const (A.raw.pair d u))
  exact (((p.pair A (plain s h)).apply (backNo H₀).value).num_eq s r)

omit s [Nonempty R] [Nonempty O] in
theorem projection (d u v : N)
    (l : B.test lessIndex u v)
    (z : project H₀ A d u (A.raw.S v) = A.raw.S u)
    (p : MapDef P₀) (a : ∀ i, P₀ (num A i) = num A (project H₀ A d u i)) :
    Shift (num A (A.raw.S d)) (num A (A.raw.S u)) (num A (A.raw.S v)) P₀ := by
  let U := num A (A.raw.S u)
  let V := num A (A.raw.S v)
  have ov : IsOrd V := numeral_ord _ _
  have uv : mem U V := (SetTree.lt_num _ _ _).mpr ((lift_lt H₀ A _ _).mpr l)
  have hi : P₀ V = U := (a _).trans (congrArg _ z)
  have lo : P₀ U = num A (A.raw.S d) :=
    (a _).trans (congrArg _ (back_order H₀ A d u u v).1)
  have inc : ∀ x y, ¬mem x U → mem x y → Through y V → mem (P₀ x) (P₀ y) := by
    intro x y b r t
    have h : mem y (omega A) := t.elim
      (fun k => (omega_ord A).1 _ (full A _) _ k) (fun k => k.symm ▸ full _ _)
    obtain ⟨j,rfl⟩ := (numbers _ _).mp h
    obtain ⟨i,k,rfl⟩ := (SetTree.below_num A _ _).mp r
    rw [a,a,SetTree.lt_num]
    exact (back_order H₀ A d u i j).2 (fun w => b ((SetTree.lt_num A _ _).mpr w)) k
  refine ⟨p,fun w => SetTree.irrefl _ (ov.1 _ uv _ w),hi,lo,inc,?_,?_⟩
  · intro x t r
    have ox : IsOrd x := r.elim (member_ord ov) (fun k => k.symm ▸ ov)
    rcases compare _ _ (numeral_ord A (A.raw.S u)) ox with m|m|m
    · exact .inl (lo ▸ inc _ _ (SetTree.irrefl _) m r)
    · exact .inr ((congrArg P₀ m).symm.trans lo).symm
    exact (t m).elim
  intro x t r
  rcases r with m|m
  · have r := inc _ _ t m (.inr rfl)
    change mem (P₀ x) (P₀ V) at r
    rw [hi] at r
    exact .inl r
  exact .inr ((congrArg P₀ m).trans hi)

#print axioms projected
#print axioms projection

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
