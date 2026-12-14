import OneYTruth.Gap.HeadKit
import OneYTruth.Gap.NamedTests

/-!
# The definitional presentation of the thin theory

Each additional relation symbol is defined by one fixed formula in the
head. The base calculus can have an empty axiom set. The arithmetic frame
and the mixed induction used for the lower bound are derived here.
-/
namespace OmegaY.PTO.Gap.Thin.Defined
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct
open _root_.OmegaY.PTO.Gap.Thin.Canonical

variable {U : Type} {V : ℕ → U → U → Prop} {k r i : ℕ} {exhaust : Bool}

def names : Set Formula := Set.range fun t => NamedTests.axiomFor t (BareRun.formula t)
def axioms (exhaust : Bool) (i : ℕ) : Set Formula := theory exhaust i ∪ names

theorem first {p : Formula} (h : p ∈ axioms exhaust i) : p.firstOrder := by
  rcases h with e|⟨t,rfl⟩
  · exact Sentences.first e
  · exact NamedTests.first _ _

theorem named_iff (H : HeadData V) :
    (∀ p ∈ names, Valid V (fun _ => True) p) ↔ BareRun.Named H := by
  constructor
  · intro h
    have a := fun t => (NamedTests.valid_iff H t (BareRun.formula t)).mp (h _ ⟨t,rfl⟩)
    exact ⟨fun t => (a t).1,fun t => (a t).2⟩
  · rintro g _ ⟨t,rfl⟩
    exact (NamedTests.valid_iff H _ _).mpr ⟨g.dom _,g.ok _⟩

theorem models [Nonempty U] :
    (∀ p ∈ axioms exhaust i, Valid V (fun _ => True) p) ↔
      ∃ M : Model exhaust i V, BareRun.Named M.toHeadData := by
  constructor
  · intro h
    obtain ⟨M⟩ := model_iff.mp (fun p hp => h p (.inl hp))
    exact ⟨M,(named_iff _).mp (fun p hp => h p (.inr hp))⟩
  · rintro ⟨M,n⟩ p (e|e)
    · exact model_iff.mpr ⟨M⟩ p e
    · exact (named_iff _).mpr n p e

theorem proof_iff {p : Formula} :
    Derives outer (axioms exhaust i) (tr p) ↔
      ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop)
        (M : Model exhaust i V), BareRun.Named M.toHeadData →
        Valid (Tests V) (Reals V) p := by
  rw [objects (fun _ h => first h)]
  constructor
  · exact fun d _ _ W M g => d W g.frame (models.mpr ⟨M,g⟩)
  · intro h U _ V _ gs
    obtain ⟨M,g⟩ := models.mp gs
    exact h V M g

theorem pure_valid {D : (U → Prop) → Prop} (non : ∃ A, D A)
    {p : Formula} (h : p.firstOrder) :
    Valid V D p ↔ Valid V (fun _ => True) p := by
  obtain ⟨A,d⟩ := non
  constructor
  · intro v σ ζ _
    exact (p.forget_real h _ _ (fun _ => False) _ _).mpr
      ((p.forget_real h _ _ (fun _ => False) _ _).mp
        (v σ (fun _ => A) (fun _ => d)))
  · intro v σ ζ _
    exact (p.forget_real h _ _ (fun _ => False) _ _).mpr
      ((p.forget_real h _ _ (fun _ => False) _ _).mp
        (v σ ζ (fun _ => trivial)))

theorem remove_core {p : Formula} :
    Derives outer (axioms exhaust i) (tr p) ↔
      Derives (Readback.thin ∅) (axioms exhaust i) (tr p) := by
  constructor
  · intro h
    apply complete
    intro U _ V D non _ hyp
    obtain ⟨M,g⟩ := (models (exhaust := exhaust) (i := i) (V := V)).mp
      fun a ha => (pure_valid non (first ha)).mp (hyp _ ha)
    exact (pure_valid non (tr_pure _)).mpr
      ((valid_iff g.frame.non g.frame.sorts _).mpr (proof_iff.mp h V M g))
  · intro h
    apply complete
    intro U _ V D _ _ hyp
    exact sound h (fun _ e => (Set.notMem_empty _ e).elim) hyp

theorem same_spectrum (exhaust : Bool) (i : ℕ) :
    spectrum outer (axioms exhaust i) =
      spectrum (Readback.thin ∅) (axioms exhaust i) := by
  ext α
  constructor
  · rintro ⟨P,h,rfl⟩
    exact ⟨P,(remove_core (p := Descent.paperWO P.index)).mp h,rfl⟩
  · rintro ⟨P,h,rfl⟩
    exact ⟨P,(remove_core (p := Descent.paperWO P.index)).mpr h,rfl⟩

def Tables (exhaust : Bool) (i k r : ℕ) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop) (M : Model exhaust i V),
    BareRun.Named M.toHeadData → letI := numOrder M.toHeadData
    ∀ (A : Raw (Tests V)) (h : KeyDecode.Numbers A), PA.PairLaw A (PA.numbers A) →
      NatPlus.Mixed M.toHeadData A → A.run = BareRun.run M.toHeadData →
      Nonempty (Rows.Series M.toHeadData A h k r)

theorem lower (b : Tables exhaust i k r) :
    Derives outer (axioms exhaust i) (tr (Sentence.scheme k r)) := by
  apply proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,l,m,eq⟩ := g.arithmetic
  obtain ⟨T⟩ := b V M g A h l m eq
  obtain ⟨I⟩ := Rows.input g.frame h l m T
  obtain ⟨Y⟩ := Enumeration.localData M g.frame I
  letI := Y.ord
  letI := Y.num
  exact (Y.C.codes M.no Y.search Y.below Y.displays).valid

#print axioms remove_core
#print axioms same_spectrum
#print axioms lower

end OmegaY.PTO.Gap.Thin.Defined
