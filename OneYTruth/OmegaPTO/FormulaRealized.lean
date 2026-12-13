import OneYTruth.OmegaPTO.FormulaAudit
import OneYTruth.OmegaPTO.Minimum
import OneYTruth.ACA.Upper

/-! Transfer of a recursively enumerable presentation to a separation
model. Existence of an external countable model alone would not supply
the required positive atom program. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Raw Function

theorem standard_truth (K n : Nat) :
    Valid standard (fun _ => True) (scheme K n) :=
  fun ρ η _ => (reflection_full ρ η K n).mpr (finite_band_truth _ _)

variable {N : Type} [Nonempty N] {V : Nat → N → N → Prop} {P : N → Prop}

theorem defined_graph (h : Transfer standard V P) (i : Nat) :
    ∃ L, Definable V P L ∧ decode V L = V i := by
  have l : standard fstIndex = fun x y => x.unpair.1 = y :=
    funext fun x => funext fun y => propext ((standardModel.fst_graph x y).trans eq_comm)
  have r : standard sndIndex = fun x y => x.unpair.2 = y :=
    funext fun x => funext fun y => propext ((standardModel.snd_graph x y).trans eq_comm)
  obtain ⟨G⟩ := h.pairing l r
  have dl := Definable₂.rel V P fstIndex
  have dr := Definable₂.rel V P sndIndex
  rw [G.L] at dl
  rw [G.R] at dr
  refine ⟨_,(Definable₂.rel V P i).pre dl dr,?_⟩
  funext x y
  apply propext
  simp only [decode,← and_assoc,← G.graph]
  simp [G.fst,G.snd]

theorem of_facts (h : Transfer standard V P) (K r lt i : Nat)
    (facts : ∀ ρ, body.Real (standard ∘ symbols K r lt i) (fun _ => False) ρ)
    (ti : Induct (Definable V P) (V lt)) :
    Valid V (Definable V P) (reflection K r) := by
  obtain ⟨L,l,hl⟩ := defined_graph h lt
  obtain ⟨E,e,he⟩ := defined_graph h i
  intro ρ η _
  let η' := update (update η 0 L) 1 E
  have eqL : decode V (η' 0) = V lt := by
    simp only [η',update_of_ne (show 0 ≠ 1 by decide),update_self]
    exact hl
  have eqE : decode V (η' 1) = V i := by
    simp only [η',update_self]
    exact he
  refine ⟨L,l,E,e,?_,?_⟩
  · apply (real_copy P K r eqL eqE _ _ safe_body).mpr
    let a := symbols K r lt i
    exact (PairClause.number_real V P a body ρ).mp (h.truth (PairClause.number a body)
      ((PairClause.number_pure a body).mpr pure)
      (fun σ => (PairClause.number_real standard _ a body σ).mpr (facts σ)) ρ)
  · apply real_wellFounded.mpr
    change Induct _ (decode V (η' 0))
    rwa [eqL]

def Presented (K r : Nat) (A : Presentation) : Prop :=
  ∃ (X : Type) (_ : LinearOrder X) (e : Nat ≃ X) (W : Bands K r X),
    (∀ x y, A.lt x y ↔ e x < e y) ∧
    REPred (fun z : Nat × Nat => atomSet e W (Nat.pair z.1 z.2))

variable {K r : Nat} {A : Presentation}

theorem Presented.facts (p : Presented K r A) :
    ∃ i, ∀ ρ, body.Real (standard ∘ symbols K r (indexOf A.index) i) (fun _ => False) ρ := by
  obtain ⟨X,o,e,W,ord,re⟩ := p
  let L := orderSet e
  let E := atomSet e W
  obtain ⟨i,ei⟩ := standard_names (fun x y => E (Nat.pair x y)) re
  let η := fun j : Nat => if j = 0 then L else E
  have hl : decode standard (η 0) = standard (indexOf A.index) := by
    rw [standard_order]
    exact funext fun x => funext fun y => propext
      ((decode_eq standardModel L x y).trans ((names_order e x y).trans (ord x y).symm))
  have he : decode standard (η 1) = standard i := by
    rw [ei]
    exact funext fun x => funext fun y => propext (decode_eq standardModel E x y)
  refine ⟨i,fun ρ => ?_⟩
  apply (real_copy (D:=fun _ => True) (ρ:=ρ) (fun _ => False) K r hl he _ _ safe_body).mp
  apply (real_decode (fun _ => False) K r _ _ safe_body).mpr
  exact ((std K r L E).real_body _).mpr (laws_of_bands (names_order e) W (names_table e W))

theorem realized {C : Nat → Presentation} (p : ∀ n, Presented K (n+1) (C n)) :
    Realized (scheme K) C := by
  intro b j M n h
  letI := M.inhabited
  obtain ⟨i,facts⟩ := (p n).facts
  exact of_facts M.sound K (n+1) (indexOf (C n).index) i facts
    (M.small _ (presented_ranked _ h))

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.standard_truth
#print axioms OmegaY.PTO.Sentence.realized
