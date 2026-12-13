import TBMS.PTO.FormulaAudit
import OneYTruth.ACA.Upper
import OneYTruth.ACA.Enumeration

namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Raw Function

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

omit [Nonempty N] in
theorem ignore_pred {p : Fml} (hp : p.Pure) (ρ : Nat → N) :
    p.Real V P ρ → p.Real V (fun _ => False) ρ := by
  suffices p.Real V P ρ ↔ p.Real V (fun _ => False) ρ from this.mp
  induction p generalizing ρ with
  | eq | rel => rfl
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih hp ρ)
  | and p q ih jh => exact and_congr (ih hp.1 ρ) (jh hp.2 ρ)
  | ex x p ih => exact exists_congr fun _ => ih hp _

omit [Nonempty N] in
theorem by_symbol {L E Q : N → Prop} {l e q : Nat}
    (hl : decode V L = V l) (he : decode V E = V e) (hq : decode V Q = V q)
    (ρ : Nat → N) (p : Fml) (scope : List Nat) (ok : safe scope p = true) :
    p.Real (language V L E Q) P ρ ↔ p.Real (V ∘ symbols l e q) P ρ := by
  induction p generalizing scope ρ with
  | eq x y => rfl
  | rel i x y =>
    simp [safe] at ok
    have hi : i < 7 := by omega
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Fml.Real,language,hl,he,hq,symbols]
  | pred _ => contradiction
  | neg p ih => exact not_congr (ih ρ scope ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih ρ scope ok.1) (jh ρ scope ok.2)
  | ex x p ih => exact exists_congr fun _ => ih _ (x :: scope) ok

theorem facts {R S : Nat → Nat → Prop} (o : IsStrictTotalOrder Nat R) {l q : Nat}
    (hl : standard l = R) (hq : standard q = S)
    (h : ∃ T : Static S R, REPred (fun z : Nat × Nat => edgeIndex T.edge z.1 z.2)) :
    ∃ e, ∀ ρ, body.Real (standard ∘ symbols l e q) (fun _ => False) ρ := by
  obtain ⟨T,re⟩ := h
  obtain ⟨e,eq⟩ := standard_names (edgeIndex T.edge) re
  refine ⟨e,fun ρ => ?_⟩
  apply (by_symbol ((decode_rel R).trans hl.symm) ((decode_rel _).trans eq.symm)
    ((decode_rel S).trans hq.symm) ρ _ _ safe_body).mp
  have order : decode standard (setOfRel S) = S := decode_rel S
  generalize hQ : setOfRel S = Q at order ⊢
  clear hq
  subst S
  exact layer T o ρ

theorem construct (h : Transfer standard V P) {I : Nat → Nat} {d : Nat}
    (re : ∀ n, ∃ e, ∀ ρ, body.Real (standard ∘ symbols (I (n+1)) e (I n))
      (fun _ => False) ρ)
    (ti : ∀ n, n < d → Induct (Definable V P) (V (I (n+1))))
    (ρ : Nat → N) (n : Nat) (Q : N → Prop) (eQ : decode V Q = V (I n))
    (bound : n ≤ d) :
    Chain V (Definable V P) ρ (d-n) Q := by
  generalize eq : d-n = k
  induction k generalizing n Q with
  | zero => trivial
  | succ k ih =>
    obtain ⟨e,f⟩ := re n
    obtain ⟨L,l,hl⟩ := defined_graph h (I (n+1))
    obtain ⟨E,j,he⟩ := defined_graph h e
    rw [Chain]
    refine ⟨L,l,E,j,?_,by rw [hl]; exact ti n (by omega),ih (n+1) _ hl (by omega) (by omega)⟩
    let a := symbols (I (n+1)) e (I n)
    apply (by_symbol hl he eQ ρ _ _ safe_body).mpr
    apply ignore_pred (P:=P) pure ρ
    exact (PairClause.number_real V P a body ρ).mp (h.truth (PairClause.number a body)
      ((PairClause.number_pure a body).mpr pure)
      (fun σ => (PairClause.number_real standard _ a body σ).mpr (f σ)) ρ)

end TBMS.PTO.Sentence
