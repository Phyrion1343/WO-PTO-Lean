import OneYTruth.Gap.SetTreeConstructible

/-!
# The two cases for the height of the common head

When there is no first uncountable constructible ordinal the head
is the full constructible class. Otherwise it is precisely the
constructible level at the least such ordinal.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {i j x y z u v d t r c : Obj A}

def Tall (A : Arithmetic W D) := ∀ x : Obj A, Ord x → HC x

structure First (a : Obj A) : Prop where
  ord : Ord a
  large : ¬ HC a
  below : ∀ i, mem i a → HC i

theorem dichotomy (A : Arithmetic W D) : Tall A ∨ ∃ a : Obj A, First a := by
  by_cases h : Tall A
  · exact .inl h
  have e : ∃ i : Obj A, Ord i ∧ ¬HC i := by
    by_contra n
    exact h (fun i o => Classical.byContradiction fun t => n ⟨_,o,t⟩)
  obtain ⟨a,o,k,q⟩ := minimal (P := fun x : Obj A => ¬HC x)
    (fun t => (hc_property t).neg) e
  exact .inr ⟨a,o,k,fun i p => Classical.byContradiction (q i p)⟩

theorem Tall.class_eq (h : Tall A) (x : Obj A) : HC x ↔ L x := by
  refine ⟨HC.inside,?_⟩
  rintro ⟨i,b,d,t,s,m⟩
  exact hc_iff_stage.mpr ⟨i,b,d,t,s,h _ s.ord,m⟩

theorem First.spec (h : First a) (i : Obj A) : mem i a ↔ HC i ∧ Ord i := by
  refine ⟨fun m => ⟨h.below i m,member_ord h.ord m⟩,?_⟩
  rintro ⟨k,o⟩
  rcases compare i a o h.ord with m|rfl|m
  · exact m
  · exact (h.large k).elim
  exact (h.large (k.down m)).elim

theorem First.limit (h : First a) : Limit a := by
  rintro ⟨i,p⟩
  have k := h.below _ p.1
  exact h.large (k.add k (before_mem p h.ord))

theorem First.omega_mem (h : First a) : mem (omega A) a :=
  (h.spec _).mpr ⟨omega_hc _,omega_ord _⟩

theorem First.class_eq (h : First a) (s : Stage a b d t) (x : Obj A) :
    mem x b ↔ HC x := by
  constructor
  · intro m
    obtain ⟨i,u,_,_,_,r,k⟩ := (s.limit h.limit _).mp m
    exact hc_iff_stage.mpr ⟨_,_,_,_,r,h.below i u,k⟩
  intro k
  obtain ⟨i,_,_,_,r,o,m⟩ := hc_iff_stage.mp k
  exact (s.nested r ((h.spec _).mpr ⟨o,r.ord⟩)).2 _ m

theorem First.no_surj (h : First a) (k : L x) : ¬Graph.Surj (V A) x (omega A) a := by
  intro s
  have l := ord_L h.ord
  have t := Small.ofSurj l k s
  exact h.large (from_subset t (fun _ _ m => h.ord.1 _ m _) l (fun _ p => p))

theorem First.boundary (h : First a) :
    ∃ b, L b ∧ (∀ x, mem x b ↔ HC x) ∧ (∀ x, mem x a ↔ mem x b ∧ Ord x) := by
  obtain ⟨_,_,_,s⟩ := stage h.ord
  exact ⟨_,s.inside,h.class_eq s,s.trace⟩

#print axioms dichotomy
#print axioms First.no_surj
#print axioms First.boundary

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
