import OneYTruth.WeakTR.MinRank

/-! Minimality, a common bound on all earlier choices, and cofinal hot steps hold simultaneously along the same path. -/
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
open Local.Diagram.Static.Rows
variable (h : ModelOf numberTruth B.test B.sets) {m : ℕ} {L : N → N}

theorem LeastRoute.heats (r : LeastRoute A h m L) :
    OftenHot A h m L := by
  intro t
  obtain ⟨i,x,l,k,g,c,_,v,_⟩ := hot_tail s h (L₀:=L) r.1 (r.charged h) t
  exact ⟨i,x,c,l,k,g,v⟩

def ShorterRanks (A : Numbers B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (L : N → N) (t : Obj A) (J : Class₂ A) :=
  Ranking (HistoryMove A m) (omega A) t J ∧
    ∀ i b, B.test lessIndex b ((countNo h m).app (L (A.raw.S i))) →
      ∃ j, B.test (stepIndex m) (L i) j ∧ (countNo h m).app j = b ∧ Ticket A J j

theorem minimal_hot {f : N → N} (p : Script.Path B A m f) :
    ∃ L t J, LeastRoute A h m L ∧ OftenHot A h m L ∧ ShorterRanks A h m L t J := by
  obtain ⟨L,r⟩ := least_route s h p
  obtain ⟨t,j,d,b⟩ := r.lower s h
  exact ⟨L,t,j,r,r.heats s h,d,b⟩

#print axioms minimal_hot
end Play
end Countable
end Inner

end OneY.WeakTR.Source
