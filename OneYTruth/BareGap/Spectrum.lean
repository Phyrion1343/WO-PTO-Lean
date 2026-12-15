import OneYTruth.BareGap.Restriction

/-! # WO in the bare language
These spectra use derivability in the original first-order calculus,
including the program for a possibly proper recursive domain.
Neither background test axioms nor an arithmetic core are postulated. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Descent
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {Γ Δ : Set Formula}

def proves (Γ : Set Formula) (Q : Declared.Order) :=
  Derives (Readback.thin ∅) Γ (Original.wo Q)

def types (Γ : Set Formula) : Set Ordinal.{0} := {x | ∃ Q, proves Γ Q ∧ Q.otp = x}
noncomputable def pto (Γ : Set Formula) := sSup (types Γ)

def Holds (H : HeadData V) (Q : Declared.Order) :=
  IsStrictTotalOrder {x // Descent.inside (Eliminate.relation H) Q.dom x}
    (fun x y => Eliminate.relation H Q.rel x.val y.val) ∧
  OnDomain (Eliminate.relation H) (Reals V) Q.dom Q.rel

theorem named (H : HeadData V) :
    ∃ K : HeadData (TestExtension.extend H), BareRun.Named K := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K⟩ := (boundary_iff (V := TestExtension.extend H)).mp
    fun p b => (TestExtension.valid (TestExtension.agrees H) (TestExtension.boundary b)).mp
      (H.boundary _ b)
  exact ⟨K,TestExtension.extension_named _ _⟩

theorem valid_translation (H : HeadData V) (p : Formula) :
    Valid V (fun _ => True) (Eliminate.translate (tr p)) ↔
      Valid (Eliminate.relation H) (Reals V) p := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K,g⟩ := named H
  rw [TestExtension.valid (TestExtension.agrees H) (Eliminate.original _),
    Eliminate.valid g,Reduct.valid_iff g.frame.non g.frame.sorts,Eliminate.tests_eq]
  rfl

theorem valid_wo (H : HeadData V) (Q : Declared.Order) :
    Valid V (fun _ => True) (Original.wo Q) ↔ Holds H Q := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨K,g⟩ := named H
  have m : ModelOf paBase (Eliminate.relation H) (Reals V) := by
    rw [← Eliminate.tests_eq]
    exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  rw [Original.wo,valid_translation H]
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty (Num V)›
    obtain ⟨P,a⟩ := m.existsSet
    exact (declared_real m _ _).mp (h (fun _ => x) (fun _ => P) (fun _ => a))
  · exact fun h _ _ _ => (declared_real m _ _).mpr h

theorem proof_iff (pure : ∀ p ∈ Γ, Formula.firstOrder p) (Q : Declared.Order) :
    proves Γ Q ↔ ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop),
      (∀ p ∈ Γ, Valid V (fun _ => True) p) → Valid V (fun _ => True) (Original.wo Q) := by
  constructor
  · intro pr U _ W hyp
    exact sound pr (fun _ e => (Set.notMem_empty _ e).elim) hyp
  intro h
  apply complete
  intro U _ W D non _ hyp
  apply (Defined.pure_valid non (Original.first Q)).mpr
  exact h W fun p m => (Defined.pure_valid non (pure p m)).mp (hyp _ m)

theorem plus_iff (n : ℕ) (Q : Declared.Order) :
    proves (plus n) Q ↔ ∀ {U : Type} {V : ℕ → U → U → Prop}
      (M : Ground V), Global M.toHeadData n → Holds M.toHeadData Q := by
  rw [proof_iff (fun _ h => plus_pure h)]
  constructor
  · intro pr U W M g
    letI : Nonempty U := ⟨M.omega⟩
    exact (valid_wo _ _).mp (pr W ((plus_models _).mpr ⟨M,g⟩))
  intro h U _ W m
  obtain ⟨M,g⟩ := (plus_models _).mp m
  exact (valid_wo M.toHeadData _).mpr (h M g)

theorem minus_iff (n : ℕ) (Q : Declared.Order) :
    proves (minus n) Q ↔ ∀ {U : Type} {V : ℕ → U → U → Prop}
      (M : Ground V), LocalSupply M.toHeadData n → Holds M.toHeadData Q := by
  rw [proof_iff (fun _ h => minus_pure h)]
  constructor
  · intro pr U W M g
    letI : Nonempty U := ⟨M.omega⟩
    exact (valid_wo _ _).mp (pr W ((minus_models _).mpr ⟨M,g⟩))
  intro h U _ W m
  obtain ⟨M,g⟩ := (minus_models _).mp m
  exact (valid_wo M.toHeadData _).mpr (h M g)

theorem lift_proof {Q : Declared.Order} (p : proves (minus n) Q) : proves (plus n) Q :=
  (plus_iff _ _).mpr fun M g => (minus_iff _ _).mp p M g.localSupply

theorem bounded (Γ : Set Formula) : BddAbove (types Γ) := by
  apply (Ordinal.bddAbove_of_small (s := Set.range Declared.Order.otp)).mono
  rintro _ ⟨Q,_,rfl⟩
  exact ⟨Q,rfl⟩

theorem otp_le {Q : Declared.Order} (p : proves Γ Q) : Q.otp ≤ pto Γ :=
  le_csSup (bounded Γ) ⟨Q,p,rfl⟩

theorem pto_le {x : Ordinal.{0}} (p : ∀ Q, proves Γ Q → Q.otp ≤ x) : pto Γ ≤ x := by
  apply csSup_le'
  rintro _ ⟨Q,q,rfl⟩
  exact p Q q

theorem sandwich (n : ℕ) : pto (minus n) ≤ pto (plus n) :=
  pto_le fun _ p => otp_le (lift_proof p)

theorem LocalSupply.restrict {H : HeadData V} {m : ℕ} (l : m ≤ n)
    (p : LocalSupply H n) : LocalSupply H m := by
  obtain ⟨z,h⟩ := p
  exact ⟨z,fun j k => h j (by omega)⟩

theorem local_mono : Monotone (fun n => pto (minus n)) := by
  intro m n l
  exact pto_le fun Q p => otp_le ((minus_iff n Q).mpr
    fun M h => (minus_iff m Q).mp p M (h.restrict l))

#print axioms valid_wo
#print axioms sandwich
end OmegaY.PTO.Gap.Thin.Bare
