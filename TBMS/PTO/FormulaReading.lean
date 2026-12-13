import TBMS.PTO.FormulaClause

namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Fml Transfer

namespace Matrix
variable {N : Type} {V : Nat → N → N → Prop} {P : N → Prop}
variable (D : PairClause.Reading V)

def R (i x y : N) := V 1 i (D.G.pair x y)
def Inside (n m f g : N) := ∀ i x y, V 2 i m → V 2 x n → V 2 y n →
  R D i (D.val f x) (D.val f y) → R D i (D.val g x) (D.val g y)
def Endpoint (n m θ b f z g : N) := ∀ i x, V 2 i m → V 2 x n → V 6 i θ →
  R D i (D.val f x) b → R D i (D.val g x) z
def Reflect := ∀ n c m θ b f z, V 2 c n → D.val f c = z → D.Inc n f → D.Low n f b →
  R D θ z b → ∃ g, D.Inc n g ∧ (∀ i, V 2 i c → D.val g i = D.val f i) ∧ D.Low n g z ∧
    Inside D n m f g ∧ Endpoint D n m θ b f z g

structure Laws : Prop where
  irrefl : ∀ x, ¬V 0 x x
  trans : ∀ x y z, V 0 x y → V 0 y z → V 0 x z
  total : ∀ x y, V 0 x y ∨ x = y ∨ V 0 y x
  seed : ∃ p E, V 0 p E ∧ ∀ i, R D i p E
  shape : ∀ i x y, R D i x y → V 0 x y
  weaken : ∀ i j x y, V 6 i j → R D j x y → R D i x y
  path : ∀ i x y z, R D i x y → R D i y z → R D i x z
  reflect : Reflect D

theorem real_edge (q x y : Nat) (hq : q < 20) (hx : x < 20) (hy : y < 20)
    (ρ : Nat → N) : (edge q x y).Real V P ρ ↔ R D (ρ q) (ρ x) (ρ y) := by
  simp only [edge,Real,D.real_paired]
  simp [R,hq.ne,hx.ne,hy.ne]

set_option maxHeartbeats 1500000 in
theorem real_inside (ρ : Nat → N) :
    inside.Real V P ρ ↔ Inside D (ρ 0) (ρ 2) (ρ 5) (ρ 7) := by
  simp (disch := decide) only [inside,real_all,real_arr,Real,D.real_slot,real_edge D]
  simp [Inside]

set_option maxHeartbeats 1500000 in
theorem real_endpoint (ρ : Nat → N) :
    endpoint.Real V P ρ ↔ Endpoint D (ρ 0) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) := by
  simp (disch := decide) only [endpoint,real_all,real_arr,Real,D.real_slot,real_edge D]
  simp [Endpoint]

set_option maxHeartbeats 1200000 in
theorem real_reflect (ρ : Nat → N) : reflect.Real V P ρ ↔ Reflect D := by
  simp (disch := decide) only [reflect,real_all,real_arr,Real,D.real_slot,real_edge D,
    real_inside D,real_endpoint D,D.real_fixed,D.real_ordered,D.real_below]
  simp [Reflect]

set_option maxHeartbeats 1200000 in
theorem real_body (ρ : Nat → N) : body.Real V P ρ ↔ Laws D := by
  simp (disch := decide) only [body,PairClause.linear,seed,shape,weaken,path,real_all,real_alt,
    real_arr,Real,real_edge D,real_reflect D]
  simp
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · exact fun h => ⟨⟨h.irrefl,h.trans,h.total⟩,h.seed,h.shape,h.weaken,h.path,h.reflect⟩

end Matrix
end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.Matrix.real_body

