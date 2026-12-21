import OneYTruth.WeakTR.ParametersAt

/-! A local answer quantifies over one ordinal bounding the witnesses. Compare all prices up to the requested one, including the requested price itself. -/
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

def answer (J K : Class₂ A) (d q p : Obj A) :=
  ∃ w, mem w d ∧ M.check J K q p w

def answers (J : Class₂ A) (d q p : Obj A) :=
  M.answer J (fun a x => J d (pair a x)) d q p

def agrees (J K : Class₂ A) (d q x : Obj A) :=
  ∀ p, Param x p → (M.answer J K d q p ↔ M.answers J x q p)

def row (J : Class₂ A) (d : Obj A) : Clause A := fun K q x =>
  mem x d ∧ (mem q x ∨ q = x) ∧
    (∀ i, mem i q → K i x) ∧ M.agrees J K d q x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem restrict_row (J K : Class₂ A) (o : IsOrd d) (q p : Obj A) :
    M.answer J (prior K q) d q p ↔ M.answer J K d q p := by
  refine exists_congr fun w => and_congr_right fun h =>
    M.localize (member_ord o h) (fun _ _ _ => Iff.rfl) ?_
  exact fun a l _ _ => and_iff_right l


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem trim (J : Class₂ A) (o : IsOrd d) (m : mem x d) (q p : Obj A) :
    M.answers (prior J d) x q p ↔ M.answers J x q p := by
  refine exists_congr fun w => and_congr_right fun h =>
    M.localize (member_ord (member_ord o m) h) ?_ ?_
  · intro a r z
    have l : mem a d := r.elim (fun b => o.1 _ (o.1 _ m _ h) _ b)
      (fun b => b.symm ▸ (show mem w d from o.1 _ m _ h))
    exact and_iff_right l
  exact fun _ _ _ _ => and_iff_right m

theorem answer_def (a : Family B Γ H) (b : Family B Γ E)
    (u : Shown B Γ p) (v : Shown B Γ q) (r : Shown B Γ l) :
    Defined B Γ (fun z => M.answer (H z) (E z) (p z) (q z) (l z)) := by
  refine exObj s ?_
  intro Y Δ π m w k
  let g := m.ground B
  exact (Defined.arithmetic s (k.mem (u.comp g))).and
    (M.low (J:=H ∘ π) (K:=E ∘ π) (Spacing.reindex (G:=H) a m)
      (Spacing.reindex (G:=E) b m) (v.comp g) (r.comp g) k)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem here_def (a : Family B Γ H) (u : Shown B Γ p) :
    Family B Γ (fun z i x => H z (p z) (pair i x)) := by
  intro Y Δ π i x m k l
  exact a m (u.comp (m.ground B)) (k.pair l)

theorem agrees_def (a : Family B Γ H) (b : Family B Γ E)
    (u : Shown B Γ p) (v : Shown B Γ q) (r : Shown B Γ l) :
    Defined B Γ (fun z => M.agrees (H z) (E z) (p z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m y k
  let g := m.ground B
  have h : Family B Δ (H ∘ π) := Spacing.reindex (G:=H) a m
  have t := r.comp g
  exact (param_def s t k).imp ((M.answer_def s (H:=H ∘ π) (E:=E ∘ π) h
    (Spacing.reindex (G:=E) b m) (u.comp g) (v.comp g) k).iff
    (M.answer_def s (H:=H ∘ π) (E:=fun z i x => H (π z) (l (π z)) (pair i x))
      h (here_def (H:=H ∘ π) h t) t (v.comp g) k))

#print axioms agrees_def
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
