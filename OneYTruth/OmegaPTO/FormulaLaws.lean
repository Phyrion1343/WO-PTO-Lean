import OneYTruth.OmegaPTO.FormulaReflect

/-! Readback of all clauses at the same chosen enumeration and atom set. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Keys
variable {X : Type} [LinearOrder X] {K r : Nat} {L E : Nat → Prop} {e : Nat ≃ X}

theorem laws_of_bands (a : Names e L) (W : Bands K r X) (t : Table K e E W.R) :
    (std K r L E).Laws := by
  have rel (k p x y : Nat) :
      (std K r L E).R k p x y ↔ W.R k (key e K p) (e x) (e y) :=
    (relation_nat _ _ _ _).trans (t k p x y)
  have ord (x y : Nat) : language standard K r L E 0 x y ↔ e x < e y := by
    rw [order_nat]; exact a x y
  constructor
  · intro x; rw [ord]; exact lt_irrefl _
  · intro x y z; rw [ord,ord,ord]; exact lt_trans
  · intro x y
    rw [ord,ord,← e.injective.eq_iff]
    exact lt_trichotomy _ _
  · obtain ⟨p,hp⟩ := e.surjective W.p
    obtain ⟨u,hu⟩ := e.surjective W.E
    obtain ⟨v,hv⟩ := key_surj e (PTO.high K X)
    refine ⟨p,u,(ord _ _).mpr (by rw [hp,hu]; exact W.lt),v,(key_high e _).mpr hv,?_⟩
    intro k l
    rw [num_order,layers_nat] at l
    rw [rel,hp,hu,hv]
    exact W.initial _ l
  · intro k v x y h
    rw [rel] at h
    rw [num_order,layers_nat,a.fits,ord]
    exact W.valid h
  · intro k v u x y f l h
    rw [rel] at h
    rw [rel]
    rw [a.fits] at f
    rw [a.earlier,key_eq e] at l
    exact W.weaken h f (le_of_lt_or_eq l)
  · exact reflect_from a t W.reflect

theorem bands_of_laws (a : Names e L) (h : (std K r L E).Laws) :
    ∃ W : Bands K r X, Table K e E W.R := by
  let D := std K r L E
  let R : Nat → Key K X → X → X → Prop := fun i q x y =>
    ∃ p, key e K p = q ∧ D.R i p (e.symm x) (e.symm y)
  have ord (x y : Nat) : language standard K r L E 0 x y ↔ e x < e y := by
    rw [order_nat]; exact a x y
  have rel (i p x y : Nat) : D.R i p x y ↔ R i (key e K p) (e x) (e y) := by
    simp only [R,Equiv.symm_apply_apply]
    constructor
    · intro h; exact ⟨p,rfl,h⟩
    · rintro ⟨q,eq,edge⟩
      have fits := (h.shape i q x y edge).2.1
      apply h.weaken i p q x y _ (.inr ((key_eq e _ _).mpr eq.symm)) edge
      rw [a.fits,← eq]
      exact (a.fits _ _).mp fits
  have table : Table K e E R :=
    fun i p x y => (relation_nat (K:=K) (r:=r) (L:=L) _ _ _ _).symm.trans (rel i p x y)
  obtain ⟨p,u,lt,v,hv,start⟩ := h.seed
  refine ⟨⟨R,e p,e u,(ord _ _).mp lt,?_,?_,?_,reflect_to a table h.reflect⟩,table⟩
  · intro i q x y
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨c,rfl⟩ := e.surjective y
    obtain ⟨t,rfl⟩ := key_surj e q
    intro edge
    have z := h.shape i t b c ((rel _ _ _ _).mpr edge)
    rw [num_order,layers_nat,a.fits,ord] at z
    exact z
  · intro i q t x y
    obtain ⟨b,rfl⟩ := e.surjective x
    obtain ⟨c,rfl⟩ := e.surjective y
    obtain ⟨s,rfl⟩ := key_surj e q
    obtain ⟨z,rfl⟩ := key_surj e t
    intro edge fits le
    apply (rel _ _ _ _).mp
    apply h.weaken _ _ s _ _ ((a.fits _ _).mpr fits) _ ((rel _ _ _ _).mpr edge)
    rw [a.earlier,key_eq e]
    exact le.lt_or_eq
  · intro i l
    rw [← (key_high e v).mp hv]
    exact (rel _ _ _ _).mp (start i (by rw [num_order,layers_nat]; exact l))

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.laws_of_bands
#print axioms OmegaY.PTO.Sentence.bands_of_laws
