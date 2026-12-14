import OneYTruth.Gap.AuxBase
import OneYTruth.Gap.Lower

/-! Link the model construction and finite proof compilation to the
original, unpadded WO ordinals. The theorem here isolates two obligations
without requiring preservation of any stronger second-order theory. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

variable {S : Signature K r m} {A : Declared.Order} {i : ℕ}

def Interprets (S : Signature K r m) (i : ℕ) :=
  ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    (B : Frame K r m N R O), Good B S →
      ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true i V),
        Nonempty (Thin.RankTransfer.Placement M.toHeadData B.test B.sets)

theorem Interprets.valid (h : Interprets S i) (pr : Original.proves i A)
    [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    {B : Frame K r m N R O} (b : Good B S) :
    B.valid (F.numbers (inductionOn (indexOf A.full.index))) := by
  intro v
  obtain ⟨U,V,M,⟨P⟩⟩ := h B b
  letI : Nonempty U := ⟨M.omega⟩
  rw [B.challenge b.n,B.agreement b.n A b.truth v]
  exact Thin.RankTransfer.back M P A (sound pr (fun _ h => False.elim h)
    (Thin.model_iff.mpr ⟨M⟩))

theorem transfer (h : Interprets S i) (pr : Original.proves i A) :
    Refute (theory S) (target A.full) := by
  apply complete
  intro B t a
  letI := t.lawful.order
  have v := Interprets.valid h pr t.good
  have f := (t.lawful.valid _).mp v
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (f _)

theorem transfer_finite (h : Interprets S i) (pr : Original.proves i A) :
    ∃ T : Theory K r m, T.Finite ∧ T ⊆ theory S ∧ Refute T (target A.full) :=
  (transfer h pr).finite

def Compiles (S : Signature K r m) :=
  ∀ P : Presentation, Refute (theory S) (target P) → ∃ t, Challenge.Realizes (K+1) t P.lt

theorem estimate (h : Interprets S i) (c : Compiles S) (pr : Original.proves i A) :
    A.otp < b (K+2) := by
  obtain ⟨t,z⟩ := c A.full (transfer h pr)
  letI := A.full.wo
  exact A.bound.trans_lt (Challenge.program z)

theorem comparison
    (u : ∀ i, ∃ r m, ∃ S : Signature (i+1) r m, Interprets S i ∧ Compiles S) :
    (∀ i, Original.pto i ≤ b (i+3) ∧ Original.pto i < omegaType) ∧
      (⨆ i, Original.pto i) = omegaType := by
  have up (i : ℕ) : Original.pto i ≤ b (i+3) := by
    obtain ⟨_,_,S,h,c⟩ := u i
    refine csSup_le' ?_
    rintro _ ⟨A,p,rfl⟩
    exact (estimate h c p).le
  have lt (i) := (up i).trans_lt (rho_lt (root _))
  exact ⟨fun i => ⟨up i,lt i⟩,Original.of_upper fun i _ p =>
    (Original.rank_le p).trans (lt i).le⟩

#print axioms transfer
#print axioms transfer_finite
#print axioms estimate
#print axioms comparison
end OmegaY.PTO.Gap.Aux
