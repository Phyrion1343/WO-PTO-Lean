import OneYTruth.Gap.Numerals
import OneYTruth.Gap.GridFormula
import OneYTruth.Gap.Index

/-!
# Object-language clocks for all internal finite prefixes

The dimension is external. Slots 0 through 9 are N, a, length, grid,
ω, b, cutoff, a+ω, u, t. The two clocks are total function graphs on
the index ordinal. The bound is strict at every index.
-/
namespace OmegaY.PTO.Gap.Thin.Check
open OneY.PairPTO.ACA.Second Reduct Formula Function
open Index GridFormula
variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def lengthAx (k : ℕ) : Formula :=
  .ex 10 (.ex 11 (.ex 12 (.and (succOf 1 10) (.and (succOf 0 11)
    (.and (power k 10 12) (times 12 11 2))))))

def cutAx (k : ℕ) : Formula :=
  .and (power k 1 5) (.ex 10 (.ex 11 (.ex 12 (.ex 13
    (.and (numeral 4 10) (.and (numeral 40 11) (.and (times 10 0 12)
      (.and (plus 12 11 13) (times 5 13 6)))))))))

def ticks : Formula :=
  .all 10 (.imp (bel 10 2) (.ex 11 (.ex 12 (.ex 13
    (.and (Graph.entry 8 10 12) (.and (Graph.entry 9 10 13)
      (.and (times 4 10 11) (.and (plus 7 11 12) (.and (plus 12 4 13)
      (.and (bel 12 6) (bel 13 6)))))))))))

def clockAx : Formula :=
  .and (bel 2 6) (.and (plus 1 4 7) (.and onIndices ticks))

def layout (k : ℕ) : Formula :=
  .and (grid k) (.and (lengthAx k) (.and (cutAx k) clockAx))

def Length (V : ℕ → U → U → Prop) (k : ℕ) (n a d : U) :=
  ∃ s j p, Succ V a s ∧ Succ V n j ∧ Power V k s p ∧ Times V p j d
def Cut (V : ℕ → U → U → Prop) (k : ℕ) (n a b c : U) :=
  Power V k a b ∧ ∃ x y m l, NatAt V 4 x ∧ NatAt V 40 y ∧ Times V x n m ∧
    Plus V m y l ∧ Times V b l c
def Ticks (V : ℕ → U → U → Prop) (d w c s u t : U) :=
  ∀ i, Mem V i d → ∃ l x y, Graph.Entry V u i x ∧ Graph.Entry V t i y ∧
    Times V w i l ∧ Plus V s l x ∧ Plus V x w y ∧ Mem V x c ∧ Mem V y c
def Layout (V : ℕ → U → U → Prop) (k : ℕ) (n a d f w b c s u t : U) :=
  IsGrid V k n a d f ∧ Length V k n a d ∧ Cut V k n a b c ∧ Mem V d c ∧
    Plus V a w s ∧ (Graph.OnDomain V u d ∧ Graph.OnDomain V t d) ∧ Ticks V d w c s u t

theorem layout_first (k : ℕ) : (layout k).firstOrder := by
  simp [layout,grid_first,lengthAx,cutAx,clockAx,ticks,firstOrder,succ_first,
    power_first,plus_first,times_first,numeral_first,Graph.entry_first,
    onIndices_first,Formula.imp,Formula.all,bel]

theorem length_real (k : ℕ) :
    (lengthAx k).Real V D σ ζ ↔ Length V k (σ 0) (σ 1) (σ 2) := by
  simp (disch := decide) only [lengthAx,Length,Real,succ_real,power_real,
    times_real,update_self,update_of_ne]

theorem cut_real (k : ℕ) :
    (cutAx k).Real V D σ ζ ↔ Cut V k (σ 0) (σ 1) (σ 5) (σ 6) := by
  simp (disch := decide) only [cutAx,Cut,Real,power_real,numeral_real,times_real,
    plus_real,update_self,update_of_ne]

theorem ticks_real :
    ticks.Real V D σ ζ ↔ Ticks V (σ 2) (σ 4) (σ 6) (σ 7) (σ 8) (σ 9) := by
  simp (disch := decide) only [ticks,Ticks,Real,real_all,real_imp,Graph.entry_real,bel,
    Mem,times_real,plus_real,update_self,update_of_ne]

theorem layout_real (k : ℕ) :
    (layout k).Real V D σ ζ ↔
      Layout V k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) := by
  simp only [layout,Layout,Real,grid_real,length_real,cut_real,clockAx,plus_real,bel,Mem,
    onIndices_real,ticks_real]

#print axioms layout_first
#print axioms layout_real
end OmegaY.PTO.Gap.Thin.Check
