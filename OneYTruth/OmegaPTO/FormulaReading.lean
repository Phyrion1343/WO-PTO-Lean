import OneYTruth.OmegaPTO.FormulaClause

/-! Decoding the first-order clauses on an arbitrary number domain.
Bounds are interpreted as supplied graphs, with no assumption that
the number sort is standard. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Fml Transfer

variable {N : Type} {V : Nat → N → N → Prop} {P : N → Prop}

structure Data {N : Type} (V : Nat → N → N → Prop) extends PairClause.Reading V where
  layers : N
  arity : N
  z : N
  S : N → N
  r_eq : V 6 = fun _ y => layers = y
  k_eq : V 7 = fun _ y => arity = y
  z_eq : V 8 = fun _ y => z = y
  s_eq : V 9 = fun x y => S x = y

namespace Data
variable (D : Data V)
def Lt (x y : N) := ∃ a, D.S a = x ∧ (D.z = y ∨ ∃ b, D.S b = y ∧ V 0 a b)
def Le (x y : N) := D.z = x ∨ ∃ a, D.S a = x ∧ (a = y ∨ V 0 a y)
def Earlier (p q : N) := ∃ i, V 2 i D.arity ∧ D.Lt (D.val p i) (D.val q i) ∧
  ∀ j, V 2 j i → D.val p j = D.val q j
def Equal (p q : N) := ∀ i, V 2 i D.arity → D.val p i = D.val q i
def Fits (q x : N) := ∀ i, V 2 i D.arity → D.Le (D.val q i) x ∧
  ∀ j, V 2 j i → ¬D.Lt (D.val q i) (D.val q j)
def High (q : N) := ∀ i, V 2 i D.arity → D.z = D.val q i
def Carry (n f g x y : N) := (D.z = x ∧ D.z = y) ∨ ∃ a,
  V 2 a n ∧ D.S (D.val f a) = x ∧ D.S (D.val g a) = y
def Move (n f g p q : N) := ∀ i, V 2 i D.arity → D.Carry n f g (D.val p i) (D.val q i)
def Inside (n f g : N) := ∀ k p q x y, V 2 x n → V 2 y n → D.Move n f g p q →
  D.R k p (D.val f x) (D.val f y) → D.R k q (D.val g x) (D.val g y)
def Endpoint (n f g l θ b z : N) := ∀ k p q x, V 2 x n → D.Move n f g p q →
  (V 2 k l ∨ k = l ∧ D.Earlier p θ) →
  D.R k p (D.val f x) b → D.R k q (D.val g x) z
def Reflect := ∀ n c l θ b f z, V 2 c n → D.val f c = z → D.Inc n f → D.Low n f b →
  D.R l θ z b → ∃ g, D.Inc n g ∧ (∀ i, V 2 i c → D.val g i = D.val f i) ∧ D.Low n g z ∧
    D.Inside n f g ∧ D.Endpoint n f g l θ b z

structure Laws : Prop where
  irrefl : ∀ x, ¬V 0 x x
  trans : ∀ x y z, V 0 x y → V 0 y z → V 0 x z
  total : ∀ x y, V 0 x y ∨ x = y ∨ V 0 y x
  seed : ∃ p E, V 0 p E ∧ ∃ t, D.High t ∧ ∀ k, V 2 k D.layers → D.R k t p E
  shape : ∀ k q x y, D.R k q x y → V 2 k D.layers ∧ D.Fits q x ∧ V 0 x y
  weaken : ∀ k p q x y, D.Fits p x → (D.Earlier p q ∨ D.Equal p q) →
    D.R k q x y → D.R k p x y
  reflect : D.Reflect

theorem real_read (f i x : Nat) (hf : f < 27) (hi : i < 27) (hx : x < 27)
    (ρ : Nat → N) : (read f i x).Real V P ρ ↔ D.val (ρ f) (ρ i) = ρ x := by
  simp only [read,Real,D.toReading.real_paired,D.get]
  simp [PairClause.Reading.val,hf.ne,hi.ne,hx.ne]

theorem real_bound (j x : Nat) (hx : x < 28) (ρ : Nat → N) :
    (bound j x).Real V P ρ ↔ ∃ z, V j (ρ x) z ∧ V 2 (ρ x) z := by
  simp [bound,Real,hx.ne]

theorem real_lt (x y : Nat) (hx : x < 24) (hy : y < 24) (ρ : Nat → N) :
    (clt x y).Real V P ρ ↔ D.Lt (ρ x) (ρ y) := by
  simp only [clt,coe,zero,real_alt,Real,D.s_eq,D.z_eq]
  simp [Lt,hx.ne,hy.ne,show y ≠ 25 by omega]

theorem real_within (x y : Nat) (hx : x < 24) (hy : y < 24) (ρ : Nat → N) :
    (within x y).Real V P ρ ↔ D.Le (ρ x) (ρ y) := by
  simp only [within,coe,zero,real_alt,Real,D.s_eq,D.z_eq]
  simp [Le,hx.ne,hy.ne]

theorem real_same (p q i : Nat) (hp : p < 22) (hq : q < 22) (hi : i < 22) (ρ : Nat → N) :
    (same p q i).Real V P ρ ↔ D.val (ρ p) (ρ i) = D.val (ρ q) (ρ i) := by
  simp only [same,Real,D.real_read p i 22 (by omega) (by omega) (by decide),
    D.real_read q i 22 (by omega) (by omega) (by decide)]
  simp [hp.ne,hq.ne,hi.ne,eq_comm]

theorem real_before (p q i j : Nat) (hp : p < 22) (hq : q < 22) (hi : i < 22) (hj : j < 22)
    (ρ : Nat → N) :
    (before p q i j).Real V P ρ ↔ D.Lt (D.val (ρ p) (ρ i)) (D.val (ρ q) (ρ j)) := by
  simp (disch := omega) only [before,Real,D.real_read,D.real_lt]
  simp [hp.ne,hq.ne,hi.ne,hj.ne,show p ≠ 23 by omega,show q ≠ 23 by omega,
    show i ≠ 23 by omega,show j ≠ 23 by omega]

theorem real_earlier (p q : Nat) (hp : p < 20) (hq : q < 20) (ρ : Nat → N) :
    (earlier p q).Real V P ρ ↔ D.Earlier (ρ p) (ρ q) := by
  simp (disch := omega) only [earlier,real_all,real_arr,Real,real_bound,
    D.real_before,D.real_same,D.k_eq]
  simp [Earlier,hp.ne,hq.ne,show p ≠ 21 by omega,show q ≠ 21 by omega]

theorem real_equal (p q : Nat) (hp : p < 20) (hq : q < 20) (ρ : Nat → N) :
    (equal p q).Real V P ρ ↔ D.Equal (ρ p) (ρ q) := by
  simp (disch := omega) only [equal,real_all,real_arr,real_bound,D.real_same,D.k_eq]
  simp [Equal,hp.ne,hq.ne]

theorem real_fits (q x : Nat) (hq : q < 20) (hx : x < 20) (ρ : Nat → N) :
    (fits q x).Real V P ρ ↔ D.Fits (ρ q) (ρ x) := by
  simp (disch := omega) only [fits,real_all,real_arr,Real,real_bound,D.real_read,
    D.real_within,D.real_before,D.k_eq]
  simp [Fits,hq.ne,hx.ne,show q ≠ 21 by omega,show q ≠ 22 by omega,show x ≠ 22 by omega]

theorem real_high (q : Nat) (hq : q < 20) (ρ : Nat → N) :
    (high q).Real V P ρ ↔ D.High (ρ q) := by
  simp (disch := omega) only [high,real_all,real_arr,Real,zero,real_bound,D.real_read,
    D.z_eq,D.k_eq]
  simp [High,hq.ne,show q ≠ 22 by omega]

theorem real_carry (ρ : Nat → N) :
    (carry 22 23).Real V P ρ ↔ D.Carry (ρ 0) (ρ 5) (ρ 7) (ρ 22) (ρ 23) := by
  simp (disch := decide) only [carry,real_alt,Real,zero,coe,D.real_read,D.s_eq,D.z_eq]
  simp [Carry]

theorem real_move (ρ : Nat → N) :
    (move 9 10).Real V P ρ ↔ D.Move (ρ 0) (ρ 5) (ρ 7) (ρ 9) (ρ 10) := by
  simp (disch := decide) only [move,real_all,real_arr,Real,real_bound,
    D.real_read,D.real_carry,D.k_eq]
  simp [Move]

set_option maxHeartbeats 2000000 in
theorem real_inside (ρ : Nat → N) :
    inside.Real V P ρ ↔ D.Inside (ρ 0) (ρ 5) (ρ 7) := by
  simp (disch := decide) only [inside,real_all,real_arr,Real,D.real_read,D.real_move,
    D.toReading.real_edge]
  simp [Inside]

set_option maxHeartbeats 1500000 in
theorem real_endpoint (ρ : Nat → N) :
    endpoint.Real V P ρ ↔ D.Endpoint (ρ 0) (ρ 5) (ρ 7) (ρ 2) (ρ 3) (ρ 4) (ρ 6) := by
  simp (disch := decide) only [endpoint,real_all,real_arr,real_alt,Real,D.real_read,D.real_move,
    D.real_earlier,D.toReading.real_edge]
  simp [Endpoint]

set_option maxHeartbeats 1200000 in
theorem real_reflect (ρ : Nat → N) : reflect.Real V P ρ ↔ D.Reflect := by
  simp (disch := decide) only [reflect,real_all,real_arr,Real,D.real_read,D.toReading.real_edge,
    D.real_inside,D.real_endpoint,D.toReading.real_fixed,D.toReading.real_ordered,D.toReading.real_below]
  simp [Reflect]

set_option maxHeartbeats 1200000 in
theorem real_body (ρ : Nat → N) : body.Real V P ρ ↔ D.Laws := by
  simp (disch := decide) only [body,PairClause.linear,seed,shape,weaken,real_all,real_alt,
    real_arr,Real,D.toReading.real_edge,D.real_high,D.real_fits,D.real_earlier,D.real_equal,
    real_bound,D.r_eq,D.real_reflect]
  simp
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · exact fun h => ⟨⟨h.irrefl,h.trans,h.total⟩,h.seed,h.shape,h.weaken,h.reflect⟩

end Data
end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.Data.real_body
