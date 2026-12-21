import OneYTruth.WeakTR.ReadRound
import OneYTruth.WeakTR.HistoryPath

/-! A bad path of the genuine program yields a real-coded path of history states. Every step has either a strict width drop or an identified payer. -/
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
variable (h : ModelOf numberTruth B.test B.sets)

def Charged (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (i j : N) :=
  B.test (stepIndex m) i j ∧ ∃ x, (widthNo h m).app i = A.raw.S x ∧
    ((widthNo h m).app j = x ∨ ColdControl A m i x ∨ HotControl A m i x)

theorem charged_bad {m : ℕ} {f : N → N} (p : Script.Path B A m f) :
    ∃ F : N → N, Indexed (fun n => num A (F n)) ∧ F A.raw.zero = A.raw.zero ∧
      ∀ i, Charged A h m (F i) (F (A.raw.S i)) := by
  obtain ⟨n,u⟩ := start_bad s h p
  rw [Script.Internal.first h A] at u
  obtain ⟨G,c,t,r⟩ := u
  have d (i : N) : ∃ x, num A x = G i := by
    obtain ⟨x,_,a,_⟩ := r i
    exact ⟨x,a⟩
  choose F e using d
  refine ⟨F,?_,SetTree.injective A ((e _).trans t),?_⟩
  · rwa [show (fun n => num A (F n)) = G from funext e]
  intro i
  have b := r i
  rw [← e i,← e (A.raw.S i),history_eq] at b
  exact ⟨b,control h A m _ _ b⟩

#print axioms charged_bad
end Play
end Countable
end Inner

end OneY.WeakTR.Source
