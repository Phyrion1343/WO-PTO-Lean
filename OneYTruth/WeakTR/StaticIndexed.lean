import OneYTruth.WeakTR.StaticStart

/-! Read a single real-coded ordinal sequence as a definable map on internal finite ordinals. -/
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

variable {b₀ : N → Obj A}

theorem as_map (c : Indexed b₀) :
    ∃ F, MapDef F ∧ ∀ i, F (num A i) = b₀ i := by
  let F x := if v : mem x (omega A) then b₀ ((numbers A _).mp v).choose else omega A
  have l (i : N) : F (num A i) = b₀ i := by
    unfold F
    rw [dif_pos (full A i)]
    exact congrArg b₀ (SetTree.injective A ((numbers A _).mp (full A i)).choose_spec)
  refine ⟨F,?_,l⟩
  intro X Γ x y p q
  have d : Defined B Γ (fun j => ∃ i, num A i = x j ∧ b₀ i = y j) := by
    refine Defined.exN ?_
    intro Y Δ π m i t
    let g := m.ground B
    exact (Defined.arithmetic s ((Expr.num A t).eq (p.comp g))).and
      (graph s c t (q.comp g))
  refine (d.or ((Defined.arithmetic s (p.mem (.const _ (omega A)))).neg.and
    (Defined.arithmetic s ((Expr.const _ (omega A)).eq q)))).congr ?_
  intro j
  constructor
  · rintro (⟨i,a,t⟩|⟨a,t⟩)
    · rw [← a,l,t]
    exact (dif_neg a).trans t
  intro h
  by_cases v : mem (x j) (omega A)
  · obtain ⟨i,e⟩ := (numbers A _).mp v
    exact .inl ⟨i,e,by rw [← l,e,h]⟩
  exact .inr ⟨v,(show F (x j) = omega A from dif_neg v).symm.trans h⟩

theorem increase (c : Indexed b₀) (r : ∀ i, IsOrd (b₀ i))
    (t : ∀ i, mem (b₀ i) (b₀ (A.raw.S i))) (i j : N) (m : mem (num A i) (num A j)) :
    mem (b₀ i) (b₀ j) := by
  let P (j : N) := mem (num A i) (num A j) → mem (b₀ i) (b₀ j)
  have v : Defined B (one N R O) P := by
    have h : Term (one N R O).num id := .inl rfl
    exact (Defined.arithmetic s (Γ:=one N R O) ((Expr.const _ (num A i)).mem (Expr.num A h))).imp
      (test s (Q:=fun t => mem (b₀ i) t) c
        (fun l => Defined.arithmetic s ((Expr.const _ (b₀ i)).mem l)))
  refine numInd s A (p:=P) v (fun h => (SetTree.zero _ _ h).elim) ?_ j m
  intro k h p
  rcases (SetTree.successor A _ _).mp p with a|a
  · exact (r _).1 _ (t k) _ (h a)
  obtain rfl := SetTree.injective A a
  exact t _

#print axioms as_map
#print axioms increase
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
