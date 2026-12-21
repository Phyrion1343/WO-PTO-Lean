import OneYTruth.WeakTR.LocalEdge

/-! Use equality of request sets at all cheaper prices to chain and restrict the reflection edges. -/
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

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

def Matches (q x y : Obj A) :=
  ∀ k, mem k q ∨ k = q → ∀ p, Param x p → (M.requests y k p ↔ M.requests x k p)

theorem edge_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => M.edge (p z) (q z) (l z)) :=
  M.archive_def s c (a.pair b)

theorem request_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => M.requests (p z) (q z) (l z)) := by
  exact M.answer_def s (H:=fun _ => M.archive) (E:=fun z => M.incoming (p z))
    (fun _ i j => M.archive_def s i j)
    (fun m i j => M.edge_def s i j (a.comp (m.ground B))) a b c

theorem matches_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => M.Matches (p z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m i t
  let r := a.comp (m.ground B)
  refine ((Defined.arithmetic s (t.mem r)).or (Defined.arithmetic s (t.eq r))).imp (allObj s ?_)
  intro Z Θ ρ n x u
  let w := (m.trans n).ground B
  let v := t.comp (n.ground B)
  exact (param_def s (b.comp w) u).imp
    ((M.request_def s (c.comp w) v u).iff (M.request_def s (b.comp w) v u))

theorem aligns (o : IsOrd z) (e : M.edge i x z) : M.Matches i x z := by
  obtain ⟨_,_,a,b⟩ := (M.edge_eq s o i x).mp e
  rintro k (m|rfl)
  · exact ((M.edge_eq s o k x).mp (a _ m)).2.2.2
  exact b

theorem of_aligns (o : IsOrd z) (a : mem x z) (l : mem i x ∨ i = x)
    (e : M.Matches i x z) : M.edge i x z := by
  let P (j : Obj A) := (mem j x ∨ j = x) → M.Matches j x z → M.edge j x z
  have p : Wide P := by
    intro X Γ j u
    exact ((Defined.arithmetic s (u.mem (.const _ x))).or
      (Defined.arithmetic s (u.eq (.const _ x)))).imp
      ((M.matches_def s u (.const _ x) (.const _ z)).imp
        (M.edge_def s u (.const _ x) (.const _ z)))
  refine Wide.induct s (P:=P) p ?_ _ l e
  intro j v c k
  refine (M.edge_eq s o j x).mpr ⟨a,c,?_,k _ (.inr rfl)⟩
  intro y m
  have n : mem j z := c.elim (fun b => o.1 _ a _ b) (fun b => b.symm ▸ a)
  have r : mem y x := c.elim (fun b => (member_ord o a).1 _ b _ m) (fun b => b ▸ m)
  refine v y m (.inl r) ?_
  rintro i (h|rfl)
  · exact k _ (.inl ((member_ord o n).1 _ m _ h))
  exact k _ (.inl m)

theorem chain (o : IsOrd z) (v : M.edge i x y) (w : M.edge i y z) : M.edge i x z := by
  have l := ((M.edge_eq s o _ _).mp w).1
  have h := member_ord o l
  obtain ⟨r,b,_⟩ := (M.edge_eq s h _ _).mp v
  refine M.of_aligns s o (o.1 _ l _ r) b ?_
  intro k t p c
  exact (M.aligns s o w k t p (c.up h r)).trans (M.aligns s h v k t p c)

theorem reflect (o : IsOrd z) (e : M.edge i x z) (p : Param x a)
    (t : M.requests z i a) :
    ∃ w, mem w x ∧ M.check M.archive (M.incoming x) i a w :=
  (M.aligns s o e i (.inr rfl) _ p).mp t

#print axioms reflect
#print axioms chain
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
