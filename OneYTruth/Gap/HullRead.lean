import OneYTruth.Gap.Hull
import OneYTruth.Gap.Arithmetic
import OneYTruth.Gap.Single

/-!
# Reading the old table through the first-order arithmetic reduct

The numbers are assumed standard in this lemma. It applies to a
well-founded head which is externally countable as well, provided the
specific hulls miss old points. The last result chooses the recursive
order uniformly before varying the reduct. It is a semantic result on
this class of models only.
-/
namespace OmegaY.PTO.Gap.Hull
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}

/-- The set domain is the image of actual sets of numbers. -/
def domain (V : ℕ → U → U → Prop) (e : Num V ≃ ℕ) (P : ℕ → Prop) : Prop :=
  Reals V (P ∘ e)

def carry {N : Type} (e : N ≃ ℕ) (P : N → Prop) : ℕ → Prop := P ∘ e.symm

theorem iso_real (e : Num V ≃ ℕ)
    (tests : ∀ i x y, Tests V i x y ↔ standard i (e x) (e y))
    (ρ : ℕ → Num V) (η : ℕ → Num V → Prop) (p : Formula) :
    p.Real (Tests V) (Reals V) ρ η ↔
      p.Real standard (domain V e) (e ∘ ρ) (carry e ∘ η) := by
  induction p generalizing ρ η with
  | eq i j => simp [Real]
  | rel i x y => exact tests i _ _
  | mem i j => simp [Real,carry]
  | neg _ ih => exact not_congr (ih ρ η)
  | and _ _ ih jh => exact and_congr (ih ρ η) (jh ρ η)
  | ex i p ih =>
    rw [Real,Real]
    constructor
    · rintro ⟨x,h⟩
      refine ⟨e x,?_⟩
      rw [← comp_update]
      exact (ih _ _).mp h
    · rintro ⟨x,h⟩
      obtain ⟨z,rfl⟩ := e.surjective x
      rw [← comp_update] at h
      exact ⟨z,(ih _ _).mpr h⟩
  | exSet i p ih =>
    rw [Real,Real]
    constructor
    · rintro ⟨A,h,w⟩
      refine ⟨carry e A,?_,?_⟩
      · simpa [domain,carry,Function.comp_def] using h
      · rw [← comp_update]
        exact (ih _ _).mp w
    · rintro ⟨A,h,w⟩
      refine ⟨A ∘ e,h,(ih _ _).mpr ?_⟩
      rw [comp_update]
      simpa [carry,Function.comp_def] using w

variable {K r : ℕ}

/-- All the local hypotheses mention the original finite syntax and
the two real codes, with no assumption of a reflection principle. -/
structure Data (V : ℕ → U → U → Prop) (K r : ℕ) where
  Y : Type
  [order : LinearOrder Y]
  [bot : OrderBot Y]
  [wf : WellFoundedLT Y]
  top : Y
  pos : ⊥ < top
  old : ∀ x, x < top → (Set.Iio x).Countable
  miss : Omits K (r+1) top
  e : Num V ≃ ℕ
  tests : ∀ i x y, Tests V i x y ↔ standard i (e x) (e y)
  read : ∀ E, E < top → Nonempty (ℕ ≃ Set.Iic E) →
    ∃ f : ℕ ≃ Set.Iic E,
      domain V e (Sentence.orderSet f) ∧ domain V e (oldCode K (r+1) E f)

theorem Data.truth (d : Data V K r) : Valid (Tests V) (Reals V) (Sentence.scheme K r) := by
  letI := d.order
  letI := d.bot
  letI := d.wf
  obtain ⟨E,h,inf,out⟩ := local_codes d.pos K r d.miss d.old
  obtain ⟨f,s,t⟩ := d.read E h inf
  intro ρ η _
  exact (iso_real d.e d.tests ρ η _).mpr (out f _ s t _ _)

theorem sentence [Nonempty U] (m : Frame V D) (d : Data V K r) :
    Valid V D (tr (Sentence.scheme K r)) :=
  (valid_iff m.non m.sorts _).mpr d.truth

theorem cofinal (K r : ℕ) :
    ∃ P : Presentation, NoSearch P.index ∧ Ordinal.type (Fair.Lt K r) ≤ P.otp ∧
      ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop},
        Frame V D → Data V K r → Valid V D (tr (strongWO P.index)) := by
  obtain ⟨P,ns,pr,lt⟩ := Single.one_strong K r
  refine ⟨P,ns,lt,?_⟩
  intro U _ V D m d
  apply (valid_iff m.non m.sorts _).mpr
  apply Second.sound pr m.aca.2
  intro p h
  rw [Set.mem_singleton_iff.mp h]
  exact d.truth

end OmegaY.PTO.Gap.Hull

#print axioms OmegaY.PTO.Gap.Hull.sentence
#print axioms OmegaY.PTO.Gap.Hull.cofinal
