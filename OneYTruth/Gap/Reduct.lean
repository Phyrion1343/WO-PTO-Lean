import OneYTruth.ACA.Strong

/-!
# First-order coding of the arithmetic reduct of a thin set universe

We use the first-order fragment of the library calculus. All variables of
the translation are object variables. Binary symbols 0 and 1 denote
membership and the diagonal predicate for natural numbers. The remaining
positive symbols include named program tests. Their interpretation is
relativized to the number sort. No external standardness assumption is made.

An arithmetic set variable is represented by an actual element of the model
whose members are all numbers. Equality of codes is never used as equality
of reals. A spare variable is used locally in the subset test.
-/
namespace OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula
variable {U : Type} (V : ℕ → U → U → Prop)

def Mem (x y : U) := V 0 x y
def NatObj (x : U) := V 1 x x
abbrev Num := {x : U // NatObj V x}
def RealObj (a : U) := ∀ x, Mem V x a → NatObj V x
def read (a : U) (x : Num V) := Mem V x.val a
def Reals (A : Num V → Prop) := ∃ a, RealObj V a ∧ read V a = A
def Tests (i : ℕ) (x y : Num V) := V (2*i+2) x.val y.val

def nv (a : ℕ) := 2*a + 1
def sv (a : ℕ) := 2*a + 2
def number (x : ℕ) : Formula := .rel 1 x x
def subset (x : ℕ) : Formula := .all 0 (.imp (.rel 0 0 x) (number 0))

def body : Formula → Formula
  | .eq x y => .eq (nv x) (nv y)
  | .rel i x y => .rel (2*i+2) (nv x) (nv y)
  | .mem x A => .rel 0 (nv x) (sv A)
  | .neg p => .neg (body p)
  | .and p q => .and (body p) (body q)
  | .ex x p => .ex (nv x) (.and (number (nv x)) (body p))
  | .exSet A p => .ex (sv A) (.and (subset (sv A)) (body p))

def width : Formula → ℕ
  | .eq x y | .rel _ x y | .mem x y => max x y + 1
  | .neg p => width p
  | .and p q => max (width p) (width q)
  | .ex x p | .exSet x p => max (x+1) (width p)

def guard : ℕ → Formula
  | 0 => .eq 0 0
  | k+1 => .and (guard k) (.and (number (nv k)) (subset (sv k)))

def tr (p : Formula) := (guard (width p)).imp (body p)

theorem subset_real {D : (U → Prop) → Prop} {η : ℕ → U → Prop} (σ : ℕ → U) (i : ℕ) :
    (subset (sv i)).Real V D σ η ↔ RealObj V (σ (sv i)) := by
  simp only [subset,real_all,real_imp,Real,number,update_self,RealObj,NatObj,Mem,
    update_of_ne (show sv i ≠ 0 by unfold sv; omega)]

theorem guard_real {D : (U → Prop) → Prop} {η : ℕ → U → Prop} (σ : ℕ → U) (k : ℕ) :
    (guard k).Real V D σ η ↔ ∀ j, j < k →
      NatObj V (σ (nv j)) ∧ RealObj V (σ (sv j)) := by
  induction k with
  | zero => simp [guard,Real]
  | succ k ih =>
    rw [guard,Real,ih,Real,subset_real]
    exact (Nat.forall_lt_succ_right).symm

theorem body_pure (p : Formula) : (body p).firstOrder := by
  induction p <;> simp_all [body,Formula.firstOrder,number,subset,Formula.all,Formula.imp]

theorem tr_pure (p : Formula) : (tr p).firstOrder := by
  have h (k) : (guard k).firstOrder := by
    induction k <;> simp_all [guard,Formula.firstOrder,number,subset,Formula.all,Formula.imp]
  exact ⟨h _,body_pure _⟩

variable {V}
structure Agrees (V : ℕ → U → U → Prop) (k : ℕ) (σ : ℕ → U) (ρ : ℕ → Num V)
    (η : ℕ → Num V → Prop) : Prop where
  nums : ∀ j, j < k → σ (nv j) = (ρ j).val
  sets : ∀ j, j < k → read V (σ (sv j)) = η j

variable {k d : ℕ} {σ : ℕ → U} {ρ : ℕ → Num V} {η : ℕ → Num V → Prop}

theorem Agrees.cut (e : Agrees V k σ ρ η) (l : d ≤ k) : Agrees V d σ ρ η :=
  ⟨fun j h => e.nums j (h.trans_le l),fun j h => e.sets j (h.trans_le l)⟩

theorem Agrees.num (e : Agrees V k σ ρ η) (i : ℕ) (a : Num V) :
    Agrees V k (update σ (nv i) a.val) (update ρ i a) η := by
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j; simp
    rw [update_of_ne (show nv j ≠ nv i by unfold nv; omega),update_of_ne h,e.nums j hj]
  · intro j hj
    rw [update_of_ne (show sv j ≠ nv i by unfold sv nv; omega),e.sets j hj]

theorem Agrees.set (e : Agrees V k σ ρ η) (i : ℕ) (a : U) :
    Agrees V k (update σ (sv i) a) ρ (update η i (read V a)) := by
  constructor
  · intro j hj
    rw [update_of_ne (show nv j ≠ sv i by unfold sv nv; omega),e.nums j hj]
  · intro j hj
    by_cases h : j = i
    · subst j; simp
    rw [update_of_ne (show sv j ≠ sv i by unfold sv; omega),update_of_ne h,e.sets j hj]

theorem correctness {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop} (p : Formula)
    (e : Agrees V (width p) σ ρ η) :
    (body p).Real V D σ ζ ↔ p.Real (Tests V) (Reals V) ρ η := by
  induction p generalizing σ ρ η with
  | eq x y =>
    rw [body,Real,Real,e.nums x (by simp [width]),e.nums y (by simp [width])]
    exact Subtype.val_inj
  | rel i x y =>
    rw [body,Real,Real,e.nums x (by simp [width]),e.nums y (by simp [width])]
    rfl
  | mem x A =>
    rw [body,Real,Real,e.nums x (by simp [width]),← e.sets A (by simp [width])]
    rfl
  | neg p ih => exact not_congr (ih e)
  | and p q ih jh => exact and_congr (ih (e.cut (le_max_left _ _))) (jh (e.cut (le_max_right _ _)))
  | ex i p ih =>
    rw [body,Real,Real]
    constructor
    · rintro ⟨a,ha,hp⟩
      have ok : NatObj V a := by simpa only [number,Real,update_self,NatObj] using ha
      exact ⟨⟨a,ok⟩,(ih ((e.num i ⟨a,ok⟩).cut (le_max_right _ _))).mp hp⟩
    · rintro ⟨a,ha⟩
      refine ⟨a.val,?_,(ih ((e.num i a).cut (le_max_right _ _))).mpr ha⟩
      simpa only [number,Real,update_self,NatObj] using a.property
  | exSet i p ih =>
    rw [body,Real,Real]
    constructor
    · rintro ⟨a,ha,hp⟩
      rw [subset_real,update_self] at ha
      exact ⟨read V a,⟨a,ha,rfl⟩,(ih ((e.set i a).cut (le_max_right _ _))).mp hp⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,hp⟩
      refine ⟨a,?_,(ih ((e.set i a).cut (le_max_right _ _))).mpr hp⟩
      rw [subset_real,update_self]
      exact ha

structure InhabitedSorts (V : ℕ → U → U → Prop) : Prop where
  num : Nonempty (Num V)
  real : ∃ a, RealObj V a

theorem pack (ρ : ℕ → Num V) (η : ℕ → Num V → Prop) (h : ∀ i, Reals V (η i)) :
    ∃ σ, Agrees V k σ ρ η ∧ ∀ j, j < k →
      NatObj V (σ (nv j)) ∧ RealObj V (σ (sv j)) := by
  unfold Reals at h
  choose a ha eq using h
  let σ := fun i => if i % 2 = 1 then (ρ (i/2)).val else a ((i-2)/2)
  have n (j) : σ (nv j) = (ρ j).val := by
    simp only [σ,nv,if_pos (show (2*j+1)%2 = 1 by omega),show (2*j+1)/2 = j by omega]
  have r (j) : σ (sv j) = a j := by
    simp only [σ,sv,if_neg (show (2*j+2)%2 ≠ 1 by omega),show (2*j+2-2)/2 = j by omega]
  refine ⟨σ,⟨fun j _ => n j,fun j _ => by rw [r,eq]⟩,?_⟩
  intro j _
  rw [n,r]
  exact ⟨(ρ j).property,ha j⟩

/-- The arbitrary Henkin set sort D of the surrounding proof calculus
never enters the truth conditions of translated sentences. -/
theorem valid_iff {D : (U → Prop) → Prop} (non : ∃ A, D A)
    (s : InhabitedSorts V) (p : Formula) :
    Valid V D (tr p) ↔ Valid (Tests V) (Reals V) p := by
  constructor
  · intro h ρ η ok
    obtain ⟨σ,ag,gd⟩ := pack (k := width p) ρ η ok
    obtain ⟨Z,hZ⟩ := non
    have a := h σ (fun _ => Z) (fun _ => hZ)
    rw [tr,real_imp,guard_real,correctness p ag] at a
    exact a gd
  · intro h σ ζ _
    rw [tr,real_imp,guard_real]
    intro gd
    obtain ⟨a,ha⟩ := s.real
    let ρ : ℕ → Num V := fun i =>
      if hi : i < width p then ⟨_,(gd i hi).1⟩ else Classical.choice s.num
    let r := fun i => if i < width p then σ (sv i) else a
    have ag : Agrees V (width p) σ ρ (read V ∘ r) :=
      ⟨fun i hi => by simp [ρ,hi],fun i hi => by simp [r,hi]⟩
    apply (correctness p ag).mpr
    apply h
    intro i
    refine ⟨r i,?_,rfl⟩
    unfold r
    split
    · exact (gd i ‹_›).2
    · exact ha

end OmegaY.PTO.Gap.Reduct
#print axioms OmegaY.PTO.Gap.Reduct.valid_iff
