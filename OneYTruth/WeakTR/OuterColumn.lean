import OneYTruth.WeakTR.LocalLaw

/-! For one predetermined price interval, solve the recurrence for the unbounded endpoint. No uniform solution class for all price intervals is used. -/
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

def ask (K : Class₂ A) (q p : Obj A) :=
  ∃ w, IsOrd w ∧ M.check M.archive K q p w

def outer : Clause A := fun K q x =>
  IsOrd x ∧ (mem q x ∨ q = x) ∧ (∀ i, mem i q → K i x) ∧
    ∀ p, Param x p → (M.ask K q p ↔ M.requests x q p)

theorem ask_def (e : Family B Γ E) (u : Shown B Γ p) (v : Shown B Γ q) :
    Defined B Γ (fun z => M.ask (E z) (p z) (q z)) := by
  refine exObj s ?_
  intro Y Δ π m w k
  let g := m.ground B
  exact (Defined.arithmetic s k.ordinal).and
    (M.low (J:=fun _ => M.archive) (K:=E ∘ π) (fun _ i j => M.archive_def s i j)
      (Spacing.reindex (G:=E) e m) (u.comp g) (v.comp g) k)

theorem low_outer : LowClause M.outer := by
  intro X Γ H q x a b c
  refine (Defined.arithmetic s c.ordinal).and
    (((Defined.arithmetic s (b.mem c)).or (Defined.arithmetic s (b.eq c))).and
      ((allObj s ?_).and (allObj s ?_)))
  · intro Y Δ π m i u
    exact (Defined.arithmetic s (u.mem (b.comp (m.ground B)))).imp (a m u (c.comp (m.ground B)))
  intro Y Δ π m p u
  let g := m.ground B
  exact (param_def s (c.comp g) u).imp
    ((M.ask_def s (E:=H ∘ π) (Spacing.reindex (G:=H) a m) (b.comp g) u).iff
      (M.request_def s (c.comp g) (b.comp g) u))

structure Column (T : Obj A) (K : Class₂ A) : Prop where
  ord : IsOrd T
  wide : WRel K
  recurs : Satisfies M.outer T K

theorem column (o : IsOrd d) : ∃ K, M.Column d K := by
  obtain ⟨K,h,r⟩ := recursion s (F:=M.outer) (M.low_outer s) o
  exact ⟨K,o,h,r⟩

variable {M}
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Column.eq (C : M.Column d K) (v : mem i d) (x : Obj A) :
    K i x ↔ IsOrd x ∧ (mem i x ∨ i = x) ∧ (∀ j, mem j i → K j x) ∧
      ∀ p, Param x p → (M.ask K i p ↔ M.requests x i p) := by
  rw [C.recurs i v x,outer]
  refine and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (forall_congr' fun j => imp_congr_right fun l => and_iff_right l) ?_))
  refine forall_congr' fun p => imp_congr_right fun _ => iff_congr ?_ Iff.rfl
  refine exists_congr fun w => and_congr_right fun h =>
    M.localize h (fun _ _ _ => Iff.rfl) ?_
  exact fun _ t _ _ => and_iff_right t

#print axioms column
#print axioms Column.eq
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
