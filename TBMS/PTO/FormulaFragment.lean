import TBMS.PTO.FormulaLower

/-! The finite-fragment equivalence in the auxiliary theory of all
true first-order arithmetic sentences. The exact ordinal theorem does
not use an assumption of finite-fragment equivalence in ACA₀. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration
variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
  {D : (N → Prop) → Prop} {Q : N → Prop} {ρ : Nat → N}

def orders (d : Nat) : Set Formula := {φ | ∃ i, i ≤ d ∧ φ = wo (stage i).index}

omit [Nonempty N] in
theorem truncate (d k : Nat) (le : k ≤ d) (h : Chain W D ρ d Q) :
    Chain W D ρ k Q := by
  induction k generalizing Q d with
  | zero => trivial
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨L,l,E,e,b,ti,tail⟩ := h
      exact ⟨L,l,E,e,b,ti,ih d (by omega) tail⟩

omit [Nonempty N] in
theorem initial (d k : Nat) (le : k ≤ d) (v : Valid W D (scheme d)) :
    Valid W D (scheme k) := by
  intro ρ η h
  obtain ⟨Q,q,s,t⟩ := (real_scheme _).mp (v ρ η h)
  exact (real_scheme _).mpr ⟨Q,q,s,truncate _ _ (Nat.succ_le_succ le) t⟩

theorem from_last (m : ModelOf numberTruth W D) (d : Nat)
    (v : Valid W D (scheme d)) : ∀ φ ∈ orders d, Valid W D φ := by
  rintro _ ⟨i,l,rfl⟩
  exact induction_valid (induction m i (initial d i l v))

theorem from_orders (m : ModelOf numberTruth W D) (d : Nat)
    (v : ∀ φ ∈ orders d, Valid W D φ) : Valid W D (scheme d) := by
  intro ρ η good
  obtain ⟨P,p⟩ := m.existsSet
  have h := m.transfer P
  have ti : ∀ i, i < d+1 → Induct D (W (name (i+1))) := by
    intro i l
    exact (real_inductionOn ρ η _).mp
      (v (wo (stage i).index) ⟨i,Nat.le_of_lt_succ l,rfl⟩ ρ η good)
  obtain ⟨Q,q,eQ⟩ := defined_graph h (name 0)
  refine (real_scheme _).mpr ⟨Q,m.closed p q,eQ,?_⟩
  suffices rec : ∀ n, ∀ T, decode W T = W (name n) → n ≤ d+1 → Chain W D ρ (d+1-n) T
    from rec 0 Q eQ (Nat.zero_le _)
  intro n Q eQ bound
  generalize eq : d+1-n = k
  induction k generalizing n Q with
  | zero => trivial
  | succ k ih =>
    obtain ⟨e,f⟩ := present n
    obtain ⟨L,l,hl⟩ := defined_graph h (name (n+1))
    obtain ⟨E,j,he⟩ := defined_graph h e
    rw [Chain]
    refine ⟨L,m.closed p l,E,m.closed p j,?_,by rw [hl]; exact ti n (by omega),
      ih (n+1) _ hl (by omega) (by omega)⟩
    let a := symbols (name (n+1)) e (name n)
    apply (by_symbol hl he eQ ρ _ _ safe_body).mpr
    apply ignore_pred (P:=P) pure ρ
    exact (PairClause.number_real W P a body ρ).mp (h.truth (PairClause.number a body)
      ((PairClause.number_pure a body).mpr pure)
      (fun σ => (PairClause.number_real standard _ a body σ).mpr (f σ)) ρ)

theorem finite_equivalence (d : Nat) :
    (∀ φ ∈ orders d, Derives arithmeticTruth {scheme d} φ) ∧
      Derives arithmeticTruth (orders d) (scheme d) := by
  constructor
  · intro φ f
    apply complete
    intro N i W D non base hyp
    exact from_last ⟨non,base⟩ d (hyp _ (Set.mem_singleton _)) φ f
  · apply complete
    intro N i W D non base hyp
    exact from_orders ⟨non,base⟩ d hyp

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.finite_equivalence

