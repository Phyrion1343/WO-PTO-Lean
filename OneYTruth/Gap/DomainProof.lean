import OneYTruth.Gap.DomainBack
import OneYTruth.Gap.DomainCode

/-!
# Upper bound for WO with declared domains

The total comparison on all numbers is used in the separating model
only. There its equivalence to the padded relation follows from truth
transfer for first-order formulas. No internal totality theorem for
the program deciding the declared domain is assumed.
-/
namespace OmegaY.PTO.Gap.Declared
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Second.Formula Descent Readback Geo Ordinal
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {d : Option ℕ} {r : ℕ}


def proves (Δ : Set Formula) (A : Order) : Prop :=
  Derives (thin ∅) Δ (Reduct.tr (declaredWO A.dom A.rel))

def types (Δ : Set Formula) : Set Ordinal.{0} :=
  {α | ∃ A : Order, proves Δ A ∧ A.otp = α}

noncomputable def pto (Δ : Set Formula) := sSup (types Δ)

variable {Δ Γ : Set Formula}

theorem transfer (models : Interprets Δ Γ) {A : Order} (pr : proves Δ A) :
    Derives aca₀ Γ (Descent.induction A.dom A.rel) := by
  obtain ⟨F,fin,sub,proof⟩ := Derives.support pr
  apply countable_complete
  intro N _ _ W D count model hyp
  obtain ⟨U,V,Z,inh,valid,⟨T⟩⟩ := models F fin sub W D count model hyp
  have ok : Reduct.InhabitedSorts V := by
    obtain ⟨B,a⟩ := T.head.existsSet
    obtain ⟨u,hu,_⟩ := T.old _ a
    exact ⟨⟨T.e (Classical.arbitrary N)⟩,u,hu⟩
  have out : Valid V Z (Reduct.tr (declaredWO A.dom A.rel)) :=
    sound proof (fun _ h => False.elim h) valid
  have inner := (Reduct.valid_iff inh ok _).mp out
  intro ρ η _
  apply (induction_real _ _).mpr
  exact fun p h prog => back T _ _ inner p h (fun i ih => prog i fun j l =>
    ih j ((within l.1 l.2.1).mpr l.2.2))

open scoped Ordinal

theorem obstruction {e : Ordinal.{0}} (w : ω ≤ e) (A : Order)
    (pr : Derives aca₀ Γ (Descent.induction A.dom A.rel))
    (real : ∀ M : Separation e (indexOf A.full.index),
      ∀ φ ∈ Γ, Valid M.W (Definable M.W M.P) φ) :
    A.otp ≤ epsilonAbove e := by
  apply A.bound.trans
  by_contra! big
  obtain ⟨M⟩ := separate A.full big
  letI := M.inhabited
  let m : ModelOf paBase M.W (Definable M.W M.P) :=
    ⟨⟨M.P,Definable.predicate _ _⟩,base_valid pa_correct M w⟩
  have a := sound pr m.base (real M) (fun _ => Classical.arbitrary M.N)
    (fun _ => M.P) (fun _ => Definable.predicate _ _)
  apply M.fails
  rw [A.agreement M.sound]
  exact induction m ((restrict_iff m _ _).mp ((induction_real _ _).mp a))

theorem strict {k : ℕ} (models : Interprets Δ (theoryAt (k+1)))
    (A : Order) (pr : proves Δ A) : A.otp < b (k+2) := by
  obtain ⟨t,fin,sub,d⟩ := Derives.support (transfer models pr)
  obtain ⟨r,hr⟩ := find_bound (Fair.Code.presentation (k+1)) fin
    (show t ⊆ Set.range (Sentence.scheme (k+1)) from sub)
  have low : A.otp ≤ epsilonAbove (Fair.Code.presentation (k+1) r).otp := by
    apply obstruction (omega_otp _) A d
    intro M p hp
    obtain ⟨n,rfl,l⟩ := hr _ hp
    exact fair_sat _ M n l
  exact low.trans_lt ((fair_bound k r).trans_eq (Final.scale_eq seven _))

theorem full_formula {ρ : ℕ → N} {η : ℕ → N → Prop} (c : Code) :
    (paperWO c).Real W D ρ η ↔ (declaredWO none (indexOf c)).Real W D ρ η := by
  simp only [paperWO,declaredWO,Real,noDesc,linearWithin,linearOn,real_all,
    real_imp,edge,domain,eq_self,true_and,true_implies]

#print axioms strict

theorem accepts {i : ℕ} (P : Presentation)
    (pr : Proven Reduct.outer (Thin.Defined.axioms true i) P) :
    proves (Thin.Defined.axioms true i) (ofFull P) := by
  apply Thin.Defined.remove_core.mp
  apply Thin.Defined.proof_iff.mpr
  intro N _ V M g σ ζ valid
  exact (full_formula P.index).mp ((Thin.Defined.proof_iff
    (p := paperWO P.index)).mp pr V M g σ ζ valid)

theorem bounds
    (low : ∀ i r, Thin.Defined.Tables true i (i+1) r)
    (high : ∀ i, Interprets (Thin.Defined.axioms true i) (theoryAt (i+2))) :
    (∀ i, b (i+2) ≤ pto (Thin.Defined.axioms true i) ∧
      pto (Thin.Defined.axioms true i) ≤ b (i+3) ∧
      pto (Thin.Defined.axioms true i) < omegaType) ∧
    (⨆ i, pto (Thin.Defined.axioms true i)) = omegaType := by
  have upper (i : ℕ) : b (i+3) ∈ upperBounds (types (Thin.Defined.axioms true i)) := by
    rintro _ ⟨A,p,rfl⟩
    exact (strict (high i) A p).le
  have left (i : ℕ) : b (i+2) ≤ pto (Thin.Defined.axioms true i) := by
    apply (fixed_fair_lub (i+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,h,l⟩ := Reduct.lower (Thin.Defined.lower (low i r))
    exact l.trans ((full_le P).trans (le_csSup ⟨_,upper i⟩ ⟨_,accepts P h,rfl⟩))
  have right (i : ℕ) : pto (Thin.Defined.axioms true i) ≤ b (i+3) :=
    csSup_le' (upper i)
  have lt (i : ℕ) := (right i).trans_lt (rho_lt (root _))
  refine ⟨fun i => ⟨left i,right i,lt i⟩,?_⟩
  have lub : IsLUB (Set.range fun i => pto (Thin.Defined.axioms true i)) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (lt i).le
    · intro x hx
      apply (seeds_cofinal 2).2
      rintro _ ⟨i,rfl⟩
      exact (left i).trans (hx ⟨i,rfl⟩)
  exact lub.ciSup_eq

#print axioms accepts
#print axioms bounds

end OmegaY.PTO.Gap.Declared
