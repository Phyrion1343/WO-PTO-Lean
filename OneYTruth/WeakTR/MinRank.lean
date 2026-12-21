import OneYTruth.WeakTR.MinPath
import OneYTruth.WeakTR.MinDigits

/-! A single rank domain provides witnesses for the full continuation from every smaller choice on a minimal bad path. -/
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
variable (h : ModelOf numberTruth B.test B.sets) {m : ℕ} {L : N → N}
  {W₀ : Class₂ A}

omit s [Nonempty R] [Nonempty O] in
theorem LeastRoute.step (r : LeastRoute A h m L) (i : N) :
    B.test (stepIndex m) (L i) (L (A.raw.S i)) :=
  (history_eq A m _ _).mp (r.2.2 i).1.1

omit s [Nonempty R] [Nonempty O] in
theorem LeastRoute.charged (r : LeastRoute A h m L) (i : N) :
    Charged A h m (L i) (L (A.raw.S i)) :=
  ⟨r.step h i,control h A m _ _ (r.step h i)⟩

def Ticket (A : Numbers B) (W₀ : Class₂ A) (j : N) := ∃ w, W₀ (num A j) w

theorem ticket_follows (g : Ranking (HistoryMove A m) (omega A) t W₀)
    (i j : N) (u : W₀ (num A i) x) (e : B.test (stepIndex m) i j) :
    ∃ y, W₀ (num A j) y ∧ mem y x := by
  have r := (history_eq A m _ _).mpr e
  have k : ¬Bad (HistoryMove A m) (num A j) := fun h =>
    (g.valid _ _ u).2.1 ((Bad.iff_step s (J:=HistoryMove A m) (history_def s A m)).mpr
      ⟨_,r,h⟩)
  obtain ⟨y,v⟩ := g.assigns _ (full A j) k
  exact ⟨y,v,g.dec _ _ _ _ r u v⟩

theorem LeastRoute.lower (r : LeastRoute A h m L) :
    ∃ t W₀, Ranking (HistoryMove A m) (omega A) t W₀ ∧
      ∀ i b, B.test lessIndex b ((countNo h m).app (L (A.raw.S i))) →
        ∃ j, B.test (stepIndex m) (L i) j ∧ (countNo h m).app j = b ∧ Ticket A W₀ j := by
  obtain ⟨t,w,k,g⟩ := r.bank s h
  refine ⟨t,w,k,?_⟩
  intro i b v
  obtain ⟨j,e,l⟩ := choose_count h m _ _ b (r.step h i)
  exact ⟨j,e,l,g i j e (by rw [l];exact v)⟩

#print axioms LeastRoute.lower
#print axioms ticket_follows
end Play
end Countable
end Inner

end OneY.WeakTR.Source
