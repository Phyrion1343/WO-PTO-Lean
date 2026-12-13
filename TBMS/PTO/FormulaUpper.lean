import TBMS.PTO.FormulaRealized
import TBMS.PTO.TowerClosure

namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Raw
open Tower
noncomputable section

local instance fairWo (n : Nat) : IsWellOrder Nat (Fair.Lt (rel n)) := wo (n+1)

def stage (n : Nat) := Fair.Code.presentation (rel n) (pr n)

theorem stage_rank (n : Nat) : (stage n).otp = rank (n+1) := rfl

theorem stage_primitive (n : Nat) : NoSearch (stage n).index := Fair.Code.primitive (pr n)

def name : Nat → Nat
  | 0 => lessIndex
  | n+1 => indexOf (stage n).index

theorem named (n : Nat) : standard (name n) = rel n := by
  cases n with
  | zero => exact standard_less
  | succ n => exact standard_order (stage n)

theorem present (n : Nat) :
    ∃ e, ∀ ρ, body.Real (standard ∘ symbols (name (n+1)) e (name n))
      (fun _ => False) ρ :=
  facts (R:=rel (n+1)) inferInstance (named (n+1)) (named n) (Fair.Code.realized (pr n))

theorem realized : Realized scheme stage := by
  intro b j M n h ρ η _
  letI := M.inhabited
  obtain ⟨Q,q,eq⟩ := defined_graph M.sound lessIndex
  rw [real_scheme]
  refine ⟨Q,q,eq,?_⟩
  simpa using (construct M.sound (d:=n+1) (I:=name) present
    (fun i l => M.small _ (presented_ranked (stage i)
      ((Tower.increasing.monotone (show i+1 ≤ n+1 from l)).trans h))) ρ 0 Q eq (Nat.zero_le _))

theorem standard_truth (n : Nat) : Valid standard (fun _ => True) (scheme n) := by
  have tower (m d : Nat) : Towers d (rel m) := by
    induction d generalizing m with
    | zero => trivial
    | succ d ih => exact ⟨rel (m+1),Tower.wo _,⟨Fair.witness (rel m)⟩,ih (m+1)⟩
  exact fun ρ η _ => (scheme_audit ρ η n).mpr (tower 0 _)

theorem bounded {B : Set Formula} (h : Correct B) :
    Tower.delta ∈ upperBounds (spectrum (Second.theory B) theory) := by
  rintro _ ⟨T,t,rfl⟩
  obtain ⟨n,le⟩ := proof_bound h realized T t
  exact le.trans (epsilon_le (n+1))

end
end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.bounded
#print axioms TBMS.PTO.Sentence.standard_truth
