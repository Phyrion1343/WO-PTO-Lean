import OneYTruth.Gap.GOneSum

/-! Transfer the order-sum equations as fixed pure arithmetical laws.
No standardness of the number sort is used in the conclusion. -/
namespace OmegaY.PTO.Gap.GOneSum
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal

open Raw Transfer Function

variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

def cell (S : Raw W) (r x : N) := S.S (S.pair r x)

def slot (r x z y : ℕ) : Fml :=
  .and (.rel fstIndex z r) (.and (.rel sndIndex z x) (.rel succIndex z y))

theorem real_slot (S : Raw W) (r x z y : ℕ) (σ : ℕ → N) :
    (slot r x z y).Real W P σ ↔ σ z = S.pair (σ r) (σ x) ∧ σ y = S.S (σ z) := by
  simp only [slot,Fml.Real,S.fst_graph,S.snd_graph,S.succ_graph]
  constructor
  · rintro ⟨l,t,h⟩
    exact ⟨by rw [l,t,S.pair_unpair],h⟩
  rintro ⟨l,t⟩
  exact ⟨by rw [l,S.left_pair],by rw [l,S.right_pair],t⟩

noncomputable def law (J L : ℕ) : Fml :=
  arr (.and (slot 0 1 2 3) (.and (slot 4 5 6 7) (.rel J 3 7)))
    (alt (.rel lessIndex 0 4) (.and (.eq 0 4) (.rel L 2 5)))

theorem real_law (S : Raw W) (J L : ℕ) (σ : ℕ → N) :
    (law J L).Real W P σ ↔
      ((σ 2 = S.pair (σ 0) (σ 1) ∧ σ 3 = S.S (σ 2)) ∧
        (σ 6 = S.pair (σ 4) (σ 5) ∧ σ 7 = S.S (σ 6)) ∧ W J (σ 3) (σ 7) →
      W lessIndex (σ 0) (σ 4) ∨ σ 0 = σ 4 ∧ W L (σ 2) (σ 5)) := by
  rw [law,real_arr,Fml.Real,real_slot S,Fml.Real,real_slot S,real_alt]
  rfl

theorem earlier {J L : ℕ} (m : Transfer standard W P) (S : Raw W)
    (j : standard J = cmp) (l : standard L = within) (r s x y : N)
    (e : W J (cell S r x) (cell S s y)) :
    W lessIndex r s ∨ r = s ∧ W L (S.pair r x) y := by
  have nat (σ : ℕ → ℕ) : (law J L).Real standard (fun _ => False) σ := by
    apply (real_law Raw.standardModel J L σ).mpr
    rintro ⟨⟨a,b⟩,⟨c,d⟩,t⟩
    rw [j,b,d,a,c] at t
    rw [l,a,standard_less]
    change _ ∨ _ ∧ within (Nat.pair _ _) _
    simpa only [within,Nat.unpair_pair] using (block (σ 0) (σ 4) (σ 1) (σ 5)).mp t
  let σ : ℕ → N
    | 0 => r
    | 1 => x
    | 2 => S.pair r x
    | 3 => cell S r x
    | 4 => s
    | 5 => y
    | 6 => S.pair s y
    | _ => cell S s y
  have u := m.truth (law J L) (by simp [law,slot,arr,alt,Fml.Pure]) nat σ
  exact (real_law S J L σ).mp u ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,e⟩

theorem bottom_excluded {J : ℕ} (m : Transfer standard W P) (S : Raw W)
    (j : standard J = cmp) (y : N) : ¬W J S.zero y := by
  have h := m.truth (arr (.rel zeroIndex 0 0) (.neg (.rel J 0 1)))
    (by simp [arr,Fml.Pure]) (by
      intro σ
      rw [real_arr,Fml.Real,Raw.standardModel.zero_graph,Fml.Real,Fml.Real,j]
      intro e t
      have l := t.1
      rw [e] at l
      exact Nat.lt_irrefl 0 l) (fun i => if i = 0 then S.zero else y)
  exact (real_arr _ _ _).mp h ((S.zero_graph _ _).mpr rfl)

theorem pair_def [Nonempty N] (S : Raw W) : DefFn₂ W P S.pair := by
  let G : PairGraph W fstIndex sndIndex :=
    ⟨S.pair,S.left,S.right,S.left_pair,S.right_pair,S.pair_unpair,
      funext fun x => funext fun y => propext ((S.fst_graph x y).trans eq_comm),
      funext fun x => funext fun y => propext ((S.snd_graph x y).trans eq_comm)⟩
  exact G.def_pair

theorem cell_def [Nonempty N] (S : Raw W) : DefFn₂ W P (cell S) := by
  have u : DefFn W P S.S := fun i j =>
    (Definable₂.rel W P succIndex i j).of_eq (fun _ => (S.succ_graph _ _).trans eq_comm)
  intro i j k
  let w := i+j+k+1
  apply ((((pair_def (P:=P) S i j w).and (u w k)).ex w)).of_eq
  intro σ
  have a : i ≠ w := by unfold w; omega
  have b : j ≠ w := by unfold w; omega
  have c : k ≠ w := by unfold w; omega
  simp [a,b,c,cell]

theorem row_def [Nonempty N] (S : Raw W) :
    Definable W P (fun r => ∀ x, P (cell S r x)) := by
  have e : Definable₂ W P (fun r x => ¬ P (cell S r x)) := by
    intro i j
    let w := i+j+1
    apply ((((cell_def (P:=P) S i j w).and ((Definable.predicate W P).use w)).ex w).neg).of_eq
    intro σ
    have a : i ≠ w := by unfold w; omega
    have b : j ≠ w := by unfold w; omega
    simp [a,b]
  simpa only [not_exists,not_not] using e.ex.neg

#print axioms earlier
#print axioms row_def
end OmegaY.PTO.Gap.GOneSum
