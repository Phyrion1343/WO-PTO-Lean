import OneYTruth.WeakTR.SingleBill
import OneYTruth.WeakTR.PathMinimum

/-! Tails of a bad path must contain genuine payments. A tail consisting of deletions would contradict its internal least width. -/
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

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

open Script.Internal
open Local.Diagram (numeral_ord)
variable (h : ModelOf numberTruth B.test B.sets)
variable {L : N → N} {m : ℕ}

theorem paid_tail (d : Indexed (fun i => num A (L i)))
    (v : ∀ i, Charged A h m (L i) (L (A.raw.S i))) (t : N) :
    ∃ i x, From A t i ∧ (widthNo h m).app (L i) = A.raw.S x ∧
      (∀ j, From A t j → ¬mem (num A ((widthNo h m).app (L j))) (num A (A.raw.S x))) ∧
      (ColdControl A m (L i) x ∨ HotControl A m (L i) x) := by
  obtain ⟨i,k,w⟩ := path_min s (observer s (L:=L) d (widthNo h m))
    (fun _ => numeral_ord _ _) t
  obtain ⟨_,x,e,r⟩ := v i
  rw [e] at w
  refine ⟨i,x,k,e,w,r.resolve_left ?_⟩
  intro q
  apply w _ k.next
  rw [q]
  exact (SetTree.successor A x _).mpr (.inr rfl)

theorem recurring {f : N → N} (p : Script.Path B A m f) :
    ∃ L : N → N, Indexed (fun i => num A (L i)) ∧ L A.raw.zero = A.raw.zero ∧
      (∀ i, Charged A h m (L i) (L (A.raw.S i))) ∧
      ∀ t, ∃ i x, From A t i ∧ (widthNo h m).app (L i) = A.raw.S x ∧
        (ColdControl A m (L i) x ∨ HotControl A m (L i) x) := by
  obtain ⟨L,d,u,r⟩ := charged_bad s h p
  refine ⟨L,d,u,r,fun t => ?_⟩
  obtain ⟨i,x,m,k,_,w⟩ := paid_tail s h (L:=L) d r t
  exact ⟨i,x,m,k,w⟩

#print axioms recurring
end Play
end Countable
end Inner

end OneY.WeakTR.Source
