import OneYTruth.WeakTR.StartCost

/-! In the product of two finite initial intervals, the final row is reserved for the variable column labels and a fixed price bound. -/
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

theorem product (n : N) (c : Obj A) :
    ∃ z, Cross (num A n) (num A n) z ∧ Grid z ∧ Available c z ∧ Param c z := by
  have g := Grid.interval s A n
  obtain ⟨z,k⟩ := cross s (num A n) (num A n)
  have p := g.cross s g k
  have a := k.available (numbered s A c n) (numbered s A c n)
  have d : Wide (fun _ : Obj A => True) := by
    intro X Γ x b
    exact (Defined.arithmetic s (b.eq b)).congr (fun _ => iff_true_intro rfl)
  obtain ⟨v,h,t⟩ := p.subset s (P:=fun _ => True) a d
  have e : v = z := SetTree.ext fun i => (t _).trans (and_iff_left trivial)
  exact ⟨z,k,p,a,e ▸ h⟩

def Blend (F C : Obj A → Obj A) (u D₀ x y : Obj A) :=
  (∃ t, x = pair u t ∧ ((¬mem t u ∧ y = D₀) ∨ (mem t u ∧ F t = y))) ∨
  (¬(∃ t, x = pair u t) ∧ C x = y)

theorem blend_def (p : MapDef F) (v : MapDef C) (u D₀ : Obj A) :
    WRel (Blend F C u D₀) := by
  intro X Γ x y k h
  have r : Defined B Γ (fun i => ∃ t, x i = pair u t) := by
    refine exObj s ?_
    intro Y Δ π m t l
    exact Defined.arithmetic s ((k.comp (m.ground B)).eq ((Expr.const _ u).pair l))
  refine (exObj s ?_).or (r.neg.and (v k h))
  intro Y Δ π m t l
  let j := m.ground B
  let a := h.comp j
  have b := Defined.arithmetic s (l.mem (.const _ u))
  exact (Defined.arithmetic s ((k.comp j).eq ((Expr.const _ u).pair l))).and
    ((b.neg.and (Defined.arithmetic s (a.eq (.const _ D₀)))).or (b.and (p l a)))

omit [Nonempty N] [Nonempty R] [Nonempty O] s in
theorem unique (u D₀ x : Obj A) (F C : Obj A → Obj A) : ∃! y, Blend F C u D₀ x y := by
  by_cases z : ∃ t, x = pair u t
  · obtain ⟨t,rfl⟩ := z
    refine ⟨if ¬mem t u then D₀ else F t, .inl ⟨_,rfl,?_⟩,?_⟩
    · by_cases a : ¬mem t u
      · exact .inl ⟨a,if_pos a⟩
      exact .inr ⟨not_not.mp a,(if_neg a).symm⟩
    rintro y (⟨l,e,k⟩|⟨a,_⟩)
    · obtain rfl := (pair_split e).2
      rcases k with ⟨a,b⟩|⟨a,b⟩
      · rw [if_pos a,b]
      rw [if_neg (not_not.mpr a),b]
    exact (a ⟨t,rfl⟩).elim
  refine ⟨C x,.inr ⟨z,rfl⟩,?_⟩
  rintro y (⟨t,a,_⟩|⟨_,a⟩)
  · exact (z ⟨_,a⟩).elim
  exact a.symm

theorem blend (p : MapDef F) (v : MapDef C) (u D₀ : Obj A) :
    ∃ H, MapDef H ∧ H (pair u u) = D₀ ∧ (∀ x, mem x u → H (pair u x) = F x) ∧
      (∀ t, ¬mem t u → H (pair u t) = D₀) ∧
      ∀ x y, mem x u → H (pair x y) = C (pair x y) := by
  let H x := (unique u D₀ x F C).choose
  have t (x y) : Blend F C u D₀ x y ↔ H x = y :=
    ⟨fun e => ((unique u D₀ x F C).choose_spec.2 _ e).symm,
      fun e => e ▸ (unique u D₀ x F C).choose_spec.1⟩
  refine ⟨H,fun a b => (blend_def s (F:=F) (C:=C) p v u D₀ a b).congr (fun _ => t _ _),
    (t _ _).mp (.inl ⟨_,rfl,.inl ⟨SetTree.irrefl _,rfl⟩⟩),?_,?_,?_⟩
  · intro x l
    exact (t _ _).mp (.inl ⟨_,rfl,.inr ⟨l,rfl⟩⟩)
  · intro x l
    exact (t _ _).mp (.inl ⟨_,rfl,.inl ⟨l,rfl⟩⟩)
  intro x y l
  refine (t _ _).mp (.inr ⟨?_,rfl⟩)
  rintro ⟨_,e⟩
  exact SetTree.irrefl u ((pair_split e).1 ▸ l)

#print axioms blend
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
