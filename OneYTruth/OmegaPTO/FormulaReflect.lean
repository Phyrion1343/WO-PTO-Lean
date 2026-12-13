import OneYTruth.OmegaPTO.FormulaKeys

/-! Equivalence with reflection for arbitrary strictly increasing
tuples. No representative is chosen for a key until its use at a
particular finite request. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Keys

variable {X : Type} [LinearOrder X] {K r : Nat} {L E : Nat → Prop} {e : Nat ≃ X}

def Table (K : Nat) (e : Nat ≃ X) (E : Nat → Prop) (R : Nat → Key K X → X → X → Prop) :=
  ∀ i p x y, E (Nat.pair (Nat.pair i p) (Nat.pair x y)) ↔ R i (key e K p) (e x) (e y)

def Reflect (R : Nat → Key K X → X → X → Prop) :=
  ∀ {n} (f : Fin n → X) (c : Fin n) {i q u},
    StrictMono f → (∀ a, f a < u) → R i q (f c) u →
    ∃ g : Fin n → X, StrictMono g ∧ (∀ a, g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ j (t : Template K n) a z, R j (eval t f) (f a) (f z) → R j (eval t g) (g a) (g z)) ∧
      (∀ j (t : Template K n) a, Earlier j (eval t f) i q →
        R j (eval t f) (f a) u → R j (eval t g) (g a) (f c))

section
variable {R : Nat → Key K X → X → X → Prop} (a : Names e L) (t : Table K e E R)
include a t

theorem reflect_to (h : (std K r L E).Reflect) : Reflect R := by
  intro n f c i q u mono low ctrl
  obtain ⟨b,rfl⟩ := e.surjective u
  obtain ⟨p,rfl⟩ := key_surj e q
  obtain ⟨v,rfl⟩ := vec_surj e f
  have rel (k p x y : Nat) :
      (std K r L E).R k p x y ↔ R k (key e K p) (e x) (e y) :=
    (relation_nat _ _ _ _).trans (t k p x y)
  have cn : language standard K r L E 2 c.val n := by rw [num_order]; exact c.isLt
  obtain ⟨g,m,fix,l,inner,outer⟩ := h n c.val i p b v (entry v c.val) cn rfl
    ((a.increasing _ _).mpr mono) ((a.low _ _ _).mpr low) ((rel _ _ _ _).mpr ctrl)
  rw [value_nat,num_order] at fix
  refine ⟨vec e n g,(a.increasing _ _).mp m,(a.low _ _ _).mp l,
    fun j ij => congrArg e (fix j.val ij),?_,?_⟩
  · intro j s x y hold
    obtain ⟨p,hp⟩ := key_surj e (eval s (vec e n v))
    obtain ⟨q,hq⟩ := key_surj e (eval s (vec e n g))
    rw [← hp] at hold
    rw [← hq]
    exact (rel j q _ _).mp (inner j p q x.val y.val
      (by rw [num_order]; exact x.isLt) (by rw [num_order]; exact y.isLt)
      ((move_iff _ _ _ _ _ _).mpr ⟨s,hp,hq⟩) ((rel _ _ _ _).mpr hold))
  · intro j s x earlier hold
    obtain ⟨p',hp⟩ := key_surj e (eval s (vec e n v))
    obtain ⟨q,hq⟩ := key_surj e (eval s (vec e n g))
    rw [← hp] at hold earlier
    rw [← hq]
    exact (rel j q _ _).mp (outer j p' q x.val (by rw [num_order]; exact x.isLt)
      ((move_iff _ _ _ _ _ _).mpr ⟨s,hp,hq⟩)
      (by rw [num_order,a.earlier]; exact earlier) ((rel _ _ _ _).mpr hold))

theorem reflect_from (h : Reflect R) : (std K r L E).Reflect := by
  intro n c i p b f z cn eq mono low ctrl
  subst z
  rw [num_order] at cn
  have rel (k p x y : Nat) :
      (std K r L E).R k p x y ↔ R k (key e K p) (e x) (e y) :=
    (relation_nat _ _ _ _).trans (t k p x y)
  obtain ⟨g,m,l,fix,inner,outer⟩ := h (vec e n f) ⟨c,cn⟩
    ((a.increasing _ _).mp mono) ((a.low _ _ _).mp low) ((rel _ _ _ _).mp ctrl)
  obtain ⟨w,rfl⟩ := vec_surj e g
  refine ⟨w,(a.increasing _ _).mpr m,?_,(a.low _ _ _).mpr l,?_,?_⟩
  · intro j jc
    rw [num_order] at jc
    exact e.injective (fix ⟨j,jc.trans cn⟩ jc)
  · intro j v u x y xn yn move hold
    rw [num_order] at xn yn
    obtain ⟨s,hv,hu⟩ := (move_iff e _ _ _ _ _).mp move
    rw [rel,hv] at hold
    rw [rel,hu]
    exact inner j s ⟨x,xn⟩ ⟨y,yn⟩ hold
  · intro j v u x xn move early hold
    rw [num_order] at xn
    obtain ⟨s,hv,hu⟩ := (move_iff e _ _ _ _ _).mp move
    rw [rel,hv] at hold
    rw [num_order,a.earlier,hv] at early
    rw [rel,hu]
    exact outer j s ⟨x,xn⟩ early hold

end
end OmegaY.PTO.Sentence

#print axioms OmegaY.PTO.Sentence.reflect_to
#print axioms OmegaY.PTO.Sentence.reflect_from
