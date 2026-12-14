import OneYTruth.Gap.Arithmetic
import OneYTruth.Gap.Descent
import OneYTruth.Gap.BandJump

/-!
# Reducing the lower comparison to two set codes

Use the linearity-and-no-descent sentence, with an unchanged program
index. Each Henkin model of the outer axioms may use a different internally
coded order and relation. Totality is not part of the target WO sentence.
-/
namespace OmegaY.PTO.Gap.Reduct
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second

def paper (c : Nat.Partrec.Code) := tr (Descent.paperWO c)
def outer := calculus Core paper

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {Γ : Set Formula} {k r : ℕ}

theorem transfer {p : Formula} :
    Derives outer Γ (tr p) ↔
      ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop) (D : (U → Prop) → Prop),
      Frame V D → (∀ ψ ∈ Γ, Valid V D ψ) → Valid (Tests V) (Reals V) p := by
  constructor
  · intro d U u V D m h
    exact (valid_iff m.non m.sorts p).mp (sound d m.core h)
  · intro h
    apply complete
    intro U u V D a b hyp
    let m : Frame V D := ⟨a,b⟩
    exact (valid_iff a m.sorts p).mpr (h V D m hyp)

theorem pure_core {p : Formula} (h : Core p) : p.firstOrder := by
  cases h with
  | laws => exact tr_pure _
  | sep i h =>
    have q (t : Formula) : (body t).firstOrder := (tr_pure t).2
    simp [sepAx,Formula.firstOrder,Formula.imp,Formula.all,number,q]
  | _ => simp [emptyAx,numAx,regAx,lessAx,number,Formula.firstOrder,Formula.imp,Formula.all]

theorem objects {p : Formula} (pure : ∀ ψ ∈ Γ, Formula.firstOrder ψ) :
    Derives outer Γ (tr p) ↔
      ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop),
      Frame V (fun _ => True) → (∀ ψ ∈ Γ, Valid V (fun _ => True) ψ) →
      Valid (Tests V) (Reals V) p := by
  rw [transfer]
  constructor
  · exact fun h _ _ V => h V _
  intro h N o T E M hyp
  have up (a : Formula) (ar : a.firstOrder) (ok : Valid T E a) :
      Valid T (fun _ => True) a := by
    obtain ⟨A,d⟩ := M.non
    intro ρ η _
    exact (a.forget_real ar _ _ (fun _ => False) _ _).mpr
      ((a.forget_real ar _ _ (fun _ => False) _ _).mp
        (ok ρ (fun _ => A) (fun _ => d)))
  exact h T ⟨⟨fun _ => False,trivial⟩,fun a ha => up a (pure_core ha) (M.core a ha)⟩
    (fun a ha => up a (pure a ha) (hyp a ha))

theorem rule {m : ℕ} {p : Fin m → Formula} {φ : Formula}
    (d : strongBase.rule m p φ) (pr : ∀ i, Derives outer Γ (tr (p i))) :
    Derives outer Γ (tr φ) := by
  apply transfer.mpr
  intro N o W E M hyp
  exact Second.Rule.valid d (fun i => (transfer.mp (pr i)) W E M hyp)

theorem base {p : Formula} (h : p ∈ strongBase.base) :
    Derives outer Γ (tr p) := by
  apply transfer.mpr
  intro N o W E M _
  exact M.aca.base p h

theorem lift {Δ : Set Formula} {p : Formula} (h : Derives strongBase Δ p)
    (extra : ∀ q ∈ Δ, Derives outer Γ (tr q)) : Derives outer Γ (tr p) := by
  induction h with
  | base a => exact base a
  | hyp a => exact extra _ a
  | rule r _ ih => exact rule r ih

theorem same_program {P : Presentation} (d : Derives outer Γ (tr (strongWO P.index))) :
    Proven outer Γ P :=
  lift (Descent.strong_paper P.index) (fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ d)

def interpretation (d : Derives outer Γ (tr (Sentence.scheme k r))) :
    Single.StrongInterpretation outer Γ k r where
  tr := tr
  base _ h := base h
  reflection := d
  rule := rule
  wo _ _ a := same_program a

/-- Need one pair of internally represented codes. The numeric operations,
including decoding of the set of edges, are evaluated in the reduct. -/
def Codes (V : ℕ → U → U → Prop) (k r : ℕ) : Prop :=
  ∃ l e : U, RealObj V l ∧ RealObj V e ∧
    (∀ ρ, Sentence.body.Real (Sentence.language (Tests V) k (r+1) (read V l) (read V e))
      (fun _ => False) ρ) ∧
    Induct (Reals V) (Sentence.decode (Tests V) (read V l))

theorem Codes.valid (a : Codes V k r) :
    Valid (Tests V) (Reals V) (Sentence.scheme k r) := by
  obtain ⟨l,e,hl,he,b,ti⟩ := a
  exact fun ρ _ _ => (Sentence.real_reflection (fun _ => False) k (r+1)).mpr
    ⟨_,⟨l,hl,rfl⟩,_,⟨e,he,rfl⟩,b ρ,ti⟩

theorem reading (pure : ∀ ψ ∈ Γ, Formula.firstOrder ψ)
    (readout : ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop), Frame V (fun _ => True) →
      (∀ ψ ∈ Γ, Valid V (fun _ => True) ψ) → Codes V k r) :
    Derives outer Γ (tr (Sentence.scheme k r)) :=
  (objects pure).mpr fun V f h => (readout V f h).valid

theorem lower (d : Derives outer Γ (tr (Sentence.scheme k r))) :
    ∃ P, Proven outer Γ P ∧ type (Fair.Lt k r) ≤ P.otp :=
  (interpretation d).witness

theorem comparison (G : ℕ → Set Formula)
    (low : ∀ n r, ∃ i, Derives outer (G i) (tr (Sentence.scheme (n+1) r)))
    (up : ∀ i P, Proven outer (G i) P → ∃ d, Heap.State.Translates d P.lt) :
    (⨆ i, woPTO outer (G i)) = omegaType := by
  refine Single.comparison (fun _ => outer) G ?_ up
  intro n r
  obtain ⟨i,h⟩ := low n r
  exact ⟨i,⟨interpretation h⟩⟩

#print axioms transfer
#print axioms objects
#print axioms same_program
#print axioms reading
#print axioms comparison
end OmegaY.PTO.Gap.Reduct
