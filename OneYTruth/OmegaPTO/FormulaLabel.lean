import OneYTruth.OmegaPTO.FormulaLift

/-! Semantic requirements on the reflection witness. The parameter
`θ` in the reflection hypothesis is the original control. It can be a
different key from that of the atom being copied. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo
variable {N : Type} [LinearOrder N] [Zero N] (M : Model N)
  (K r : N) (L : N → N → Prop) (R : N → N → N → N → Prop)

def Inc (n f : N) := ∀ x y, x < y → y < n → L (M.atIndex f x) (M.atIndex f y)

def Reads (f k p x y : N) :=
  ∀ q, Lift M K f p q → R k q (M.atIndex f x) (M.atIndex f y)

structure Target : Prop where
  order_def : Bin M L
  atom_def : ∀ {f g h j}, Fn M f → Fn M g → Fn M h → Fn M j →
    Ad M (fun i => R (f i) (g i) (h i) (j i))
  trans : ∀ x y z, L x y → L y z → L x z
  seed : ∃ u v, L u v ∧ ∀ f l p, M.atIndex f 0 = u → M.atIndex f (M.S 0) = v →
    l < r → Fits M.S M.atIndex K p 0 → Reads M K R f l p 0 (M.S 0)
  weaken : ∀ n f l p v x y, Inc M L n f → x < n →
    Fits M.S M.atIndex K p x → Fits M.S M.atIndex K v x →
    Below M.S M.atIndex K p v → Reads M K R f l v x y → Reads M K R f l p x y
  reflect : ∀ n c k θ f, c < n → Inc M L (M.S n) f →
    Fits M.S M.atIndex K θ c → Reads M K R f k θ c n →
    ∃ g, Inc M L n g ∧ (∀ i, i < c → M.atIndex g i = M.atIndex f i) ∧
      (∀ i, i < n → L (M.atIndex g i) (M.atIndex f c)) ∧
      (∀ l p x y, Fits M.S M.atIndex K p x → x < y → y < n →
        Reads M K R f l p x y → Reads M K R g l p x y) ∧
      (∀ l p x, Fits M.S M.atIndex K p x → x < n →
        (l < k ∨ l = k ∧ Earlier M.S M.atIndex K p θ) →
        Reads M K R f l p x n →
        ∀ q, Lift M K g p q → R l q (M.atIndex g x) (M.atIndex f c))

def Maps (A : Plan N) (t f : N) :=
  Inc M L (A.width t) f ∧ ∀ l p x y, A.edge t l p x y → Reads M K R f l p x y

end OmegaY.PTO.Sentence.Local
