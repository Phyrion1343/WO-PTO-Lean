import OneYTruth.WeakTR.ScriptShape

/-! Primitive-recursive access to the columns, parents, and bad roots of the actual history state. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed
noncomputable def width (m i : ℕ) := (expr m i).values.length
noncomputable def atHeight (m i x : ℕ) := Chart.peak (Chart.initial (state m i)) x
noncomputable def atTop (m i x : ℕ) := Chart.tip (Chart.initial (state m i)) x
noncomputable def atPar (m i r x : ℕ) :=
  Chart.up (Chart.row (Chart.initial (state m i)) r).2 x
noncomputable def atRoot (m i : ℕ) := Chart.search (state m i) (width m i-1)

variable {x y r k a : ℕ}

theorem atHeight_eq (v : x < width m i) : atHeight m i x = ht (expr m i) x := by
  rw [atHeight,← reads]
  exact (Chart.initial_ok _).peak v

theorem atTop_eq (v : x < width m i) : atTop m i x = top (expr m i) x := by
  rw [atTop,← reads]
  exact (Chart.initial_ok _).tip v

theorem atPar_eq (v : x < width m i) (r : ℕ) : atPar m i r x = par (expr m i) r x := by
  rw [atPar,← reads]
  exact ((Chart.initial_ok _).rows r).edges x v

theorem atRoot_eq (v : 0 < width m i) :
    atRoot m i = (findBadRoot (expr m i).values (expr m i).legal (width m i-1)).map
      Chart.address := by
  rw [atRoot,← reads]
  exact Chart.search_eq _ (show width m i - 1 < width m i by omega)

theorem atRoot_iff (v : 0 < width m i) :
    atRoot m i = some (k,r,a) ↔ Hit (expr m i) k r a := by
  rw [atRoot_eq v]
  constructor
  · intro h
    obtain ⟨⟨k',r',a'⟩,l,e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ : k' = k ∧ r' = r ∧ a' = a := by simpa [Chart.address] using e
    exact (findBadRoot_sound _ _ _ l).2
  intro h
  unfold width
  rw [h.search]
  rfl

theorem width_pr (m) : Primrec (width m) := Primrec.list_length.comp (expr_pr m)
theorem state_list (m) : Primrec (state m) :=
  (expr_pr m).of_eq (reads m)
theorem atHeight_pr (m) : Primrec₂ (atHeight m) :=
  Primrec₂.mk (Chart.peak_pr.comp (Chart.initial_pr.comp ((state_list m).comp Primrec.fst)) Primrec.snd)
theorem atTop_pr (m) : Primrec₂ (atTop m) :=
  Primrec₂.mk (Chart.tip_pr.comp (Chart.initial_pr.comp ((state_list m).comp Primrec.fst)) Primrec.snd)
theorem atPar_pr {α : Type} [Primcodable α] {p q r : α → ℕ} (m)
    (h : Primrec p) (t : Primrec q) (u : Primrec r) : Primrec fun x => atPar m (p x) (q x) (r x) :=
  Chart.up_pr.comp (Primrec.snd.comp (Chart.row_pr.comp
    (Chart.initial_pr.comp ((state_list m).comp h)) t)) u
theorem atRoot_pr (m) : Primrec (atRoot m) :=
  Chart.search_pr.comp (state_list m) (Primrec.nat_sub.comp (width_pr m) (Primrec.const 1))

#print axioms atRoot_iff
#print axioms atPar_pr
end Script

end OneY.WeakTR
