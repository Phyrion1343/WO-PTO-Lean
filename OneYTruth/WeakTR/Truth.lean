import OneYTruth.ACA.Strong
import OneYTruth.WeakTR.Spectrum
import OneYTruth.WeakTR.Base

/-! Temporary arithmetic truths and their finite use, with unchanged nonstandard models. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {b : Bool} {A : Presentation}

def plus (b : Bool) (s : Set Formula) : Theory 0 1 1 :=
  theory b ∪ F.numbers '' s

def withTruth (b : Bool) (A : Presentation) :=
  Refute (plus b numberTruth) (target A)

def strong (b : Bool) (A : Presentation) :=
  Refute (theory b) [⟨false,0,F.numbers (strongWO A.index)⟩]

theorem forget {b : Bool} {A : Presentation} (h : strong b A) : proves b A := by
  apply (models_iff _ _).mpr
  intro B s v a
  apply Refute.sound h B s v
  intro t w
  obtain rfl := List.mem_singleton.mp w
  apply Claim.neg.mpr
  intro d
  simp only [strongWO,F.numbers,F.holds_both] at d
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) d.2.2

theorem temporary (h : ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
    (M : Structure N R O), Model b M → ModelOf numberTruth M.test M.sets →
      Induct M.sets (M.test (indexOf A.index))) : withTruth b A := by
  apply OmegaY.PTO.Gap.Aux.complete
  intro B m a
  have d : Models B (theory b) := fun _ hp => m _ (.inl hp)
  let E := lawful d
  let s := normalize d
  have t : ModelOf numberTruth E.norm.test E.norm.sets := by
    refine ⟨s.base.existsSet,?_⟩
    intro p k
    cases k with
    | number f =>
      apply (E.norm.valid_numbers s.eq p).mp
      exact (E.valid _).mpr (((repackMap B).valid (proper_numbers p)).mpr
        (m _ (.inr ⟨p,f,rfl⟩)))
    | induction => exact s.setInd
    | comp _ f => exact s.full _ _ _ f
  let p : Form := F.numbers (inductionOn (indexOf A.index))
  let w := Val.ident.subst (Env.read 0)
  have z := (E.norm.challenge s.eq (E.env w) A).mpr (h _ s t)
  have g := ((repackMap B).holds (proper_numbers _) w).mp ((E.holds p w).mp z)
  exact Claim.neg.mp (a ⟨false,0,p⟩ (by simp [target,p])) g

theorem finite_truth (d : withTruth b A) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧ Refute (plus b s) (target A) := by
  obtain ⟨T,f,u,p⟩ := Refute.finite d
  let G := T ∩ ((F.numbers : Formula → Form) '' numberTruth)
  have e : ∀ z : G, ∃ q, numberTruth q ∧ F.numbers q = z.val := fun z => z.property.2
  choose q h using e
  letI : Finite G := f.inter_of_left _
  refine ⟨Set.range q,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (h z).1
  apply iff_models.mpr
  intro B m
  apply (iff_models.mp p) B
  intro z hz
  apply m
  rcases u hz with a|a
  · exact .inl a
  let y : G := ⟨z,hz,a⟩
  exact .inr ⟨_,⟨y,rfl⟩,(h y).2⟩

theorem sound_plus {B : Diagram} (m : Models B (theory b)) {s : Set Formula}
    (pr : Refute (plus b s) (target A))
    (g : ∀ p ∈ s, Valid (lawful m).norm.test (lawful m).norm.sets p) :
    Induct (lawful m).norm.sets ((lawful m).norm.test (indexOf A.index)) := by
  have ok : Models B (plus b s) := by
    rintro p (x|⟨p,u,rfl⟩)
    · exact m _ x
    apply ((repackMap B).valid (proper_numbers p)).mp
    exact ((lawful m).valid _).mp (((lawful m).norm.valid_numbers (normalize m).eq p).mpr (g p u))
  let E := lawful m
  let p : Form := F.numbers (inductionOn (indexOf A.index))
  let w := Val.ident.subst (Env.read 0)
  by_contra z
  apply Refute.sound pr B ok Val.ident
  intro t l
  obtain rfl := List.mem_singleton.mp l
  apply Claim.neg.mpr
  intro h
  exact z ((E.norm.challenge (normalize m).eq (E.env w) A).mp
    ((E.holds p w).mpr (((repackMap B).holds (proper_numbers _) w).mpr h)))

theorem prove_strong (h : ∀ (B : Diagram) (m : Models B (theory b)),
    Valid (lawful m).norm.test (lawful m).norm.sets (strongWO A.index)) :
    strong b A := by
  apply OmegaY.PTO.Gap.Aux.complete
  intro B m a
  let E := lawful m
  have u := (E.norm.valid_numbers (normalize m).eq _).mpr (h B m)
  have v := ((repackMap B).valid (proper_numbers _)).mp ((E.valid _).mp u)
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (v _)

#print axioms temporary
#print axioms sound_plus

end OneY.WeakTR.Source
