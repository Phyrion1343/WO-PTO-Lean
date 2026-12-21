import OneYTruth.WeakTR.ColdDescent

/-! In any putative bad path the extraction payments are cofinal. Choose a minimal attainable label on a tail, with no choice of a sequence of labels. -/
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

open Play
variable {L₀ : N → N}

theorem tail_rate (d : Indexed (fun i => num A (L₀ i))) (m : ℕ) (t : N) :
    ∃ i, ∃ w : Obj A, From A t i ∧ Rate s H₀ m (L₀ i) w ∧
      ∀ j, From A t j → ∀ y, Rate s H₀ m (L₀ j) y → ¬mem y w := by
  let P (x : Obj A) := ∃ i, From A t i ∧ Rate s H₀ m (L₀ i) x
  have p : Wide P := by
    intro X Γ x h
    refine Defined.exN ?_
    intro Y Δ π g i k
    have a : Known B Δ (fun z => L₀ (i z)) := by
      intro Z Θ ρ j v l
      exact (graph s d (v.num k) (Expr.num A l)).congr (fun _ =>
        ⟨fun eq => SetTree.injective A eq,congrArg (num A)⟩)
    exact ((Defined.arithmetic s ((Expr.const _ (num A t)).mem (Expr.num A k))).or
      (Defined.eqN s (Term.const t) k)).and (rate_def s H₀ m a (h.comp (g.ground B)))
  obtain ⟨y,k⟩ := ready s _ (actual_shape H₀ A m (L₀ t))
  obtain ⟨w,_,⟨i,h,r⟩,v⟩ := Wide.minimal s (P:=P) p ⟨_,k.1,t,.inr rfl,k⟩
  exact ⟨i,w,h,r,fun j l z u b => v _ b ⟨j,l,u⟩⟩

theorem hot_tail (d : Indexed (fun i => num A (L₀ i)))
    (a : ∀ i, Charged A H₀ m (L₀ i) (L₀ (A.raw.S i))) (t : N) :
    ∃ i x, From A t i ∧ (widthNo H₀ m).app (L₀ i) = A.raw.S x ∧
      (widthNo H₀ m).app (L₀ (A.raw.S i)) ≠ x ∧ HotControl A m (L₀ i) x := by
  obtain ⟨i,w,p,r,k⟩ := tail_rate s H₀ (L₀:=L₀) d m t
  obtain ⟨e,x,v,b⟩ := a i
  have bad : ¬∃ y : Obj A, Rate s H₀ m (L₀ (A.raw.S i)) y ∧ mem y w :=
    fun ⟨y,u,h⟩ => k _ p.next _ u h
  have l : (widthNo H₀ m).app (L₀ (A.raw.S i)) ≠ x :=
    fun f => bad (drop_decrease s H₀ m _ _ e (v.trans (congrArg _ f.symm)) r)
  refine ⟨i,x,p,v,l,(b.resolve_left l).resolve_left ?_⟩
  rintro ⟨q,c,_,pay,_⟩
  exact bad (cold_decrease s H₀ m _ _ _ _ _ e v pay r)

theorem hot_recurs {f : N → N} (p : Script.Path B A m f) :
    ∃ L₀ : N → N, Indexed (fun i => num A (L₀ i)) ∧ L₀ A.raw.zero = A.raw.zero ∧
      (∀ i, Charged A H₀ m (L₀ i) (L₀ (A.raw.S i))) ∧
      ∀ t, ∃ i x, From A t i ∧ (widthNo H₀ m).app (L₀ i) = A.raw.S x ∧
        (widthNo H₀ m).app (L₀ (A.raw.S i)) ≠ x ∧ HotControl A m (L₀ i) x := by
  obtain ⟨L,d,h,u⟩ := charged_bad s H₀ p
  exact ⟨L,d,h,u,hot_tail s H₀ (L₀:=L) d u⟩

#print axioms hot_recurs

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
