import OneYTruth.WeakTR.ReadNesting

/-! All possible successors are separated by their real cut, the price used, and the condition on competing incoming rows. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

variable (A : Source.Numbers B)

def ColdControl (A : Source.Numbers B) (m : ℕ) (i x : N) :=
  ∃ k c a, Pays A m i A.raw.zero k c ∧ Toll A m i k a c x ∧
    (∀ r b y, B.test lessIndex r k → Toll A m i r b y x →
      B.test lessIndex b a ∧ Toll A m i r b b a)

def HotControl (A : Source.Numbers B) (m : ℕ) (i x : N) :=
  ∃ c k, Pays A m i (atNum A 1) A.raw.zero c ∧ Toll A m i k c c x ∧
    (∀ r b y, Toll A m i r b y x →
      B.test lessIndex b c ∨ b = c ∧ y = c ∧ r = k)

theorem control (m : ℕ) (i z : N) (e : B.test (stepIndex m) i z) :
    ∃ x, (widthNo h m).app i = A.raw.S x ∧
      ((widthNo h m).app z = x ∨ ColdControl A m i x ∨ HotControl A m i x) := by
  obtain ⟨x,v,q⟩ := cases_of_child h A m i z e
  refine ⟨x,v,?_⟩
  rcases q with l|⟨k,c,l⟩|⟨c,l⟩
  · exact .inl l
  · obtain ⟨a,t,q⟩ := charge h A m i x c k v l
    exact .inr (.inl ⟨k,c,a,l,t,q⟩)
  exact .inr (.inr ⟨c,_,l,ceiling h A m i x c v l⟩)

#print axioms control

end Internal
end Script

end OneY.WeakTR
