import OneYTruth.WeakTR.MinEdge

/-! All unchosen shorter histories are good. One and the same internal ordinal ranks the entire collection. -/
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

def LeastRoute (A : Numbers B) (h : ModelOf numberTruth B.test B.sets)
    (m : ℕ) (L : N → N) :=
  Indexed (fun n => num A (L n)) ∧ L A.raw.zero = A.raw.zero ∧
    ∀ i, Minimal A h m (num A (L i)) (L (A.raw.S i))

theorem least_route {f : N → N} (p : Script.Path B A m f) :
    ∃ L, LeastRoute A h m L := by
  obtain ⟨n,u⟩ := start_bad s h p
  rw [Script.Internal.first h A] at u
  obtain ⟨G,c,t,r⟩ := least_bad s h u
  have d (i : N) : ∃ x, num A x = G i := by
    obtain ⟨_,_,⟨⟨x,_,a,_⟩,_⟩,_⟩ := r i
    exact ⟨x,a⟩
  choose F e using d
  refine ⟨F,?_,SetTree.injective A ((e _).trans t),?_⟩
  · rwa [show (fun n => num A (F n)) = G from funext e]
  intro i
  obtain ⟨j,l,k⟩ := r i
  rw [e i,SetTree.injective A ((e _).trans l.symm)]
  exact k

omit s [Nonempty R] [Nonempty O] in
theorem LeastRoute.earlier (r : LeastRoute A h m L) (i j : N)
    (e : B.test (stepIndex m) (L i) j)
    (v : B.test lessIndex ((countNo h m).app j) ((countNo h m).app (L (A.raw.S i)))) :
    ¬Bad (HistoryMove A m) (num A j) :=
  fun g => (r.2.2 i).2 j ⟨(history_eq A m _ _).mpr e,g⟩ v

theorem LeastRoute.bank (r : LeastRoute A h m L) :
    ∃ t w, Ranking (HistoryMove A m) (omega A) t w ∧
      ∀ i j, B.test (stepIndex m) (L i) j →
        B.test lessIndex ((countNo h m).app j) ((countNo h m).app (L (A.raw.S i))) →
        ∃ v, w (num A j) v := by
  obtain ⟨t,w,k⟩ := rank s (J:=HistoryMove A m) (history_def s A m) (omega A)
  exact ⟨t,w,k,fun i j e v => k.assigns _ (full _ _) (r.earlier h i j e v)⟩

#print axioms least_route
#print axioms LeastRoute.bank
end Play
end Countable
end Inner

end OneY.WeakTR.Source
