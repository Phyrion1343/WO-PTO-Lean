import TBMS.PTO.FormulaLower
import OneYTruth.ACA.Strong

/-! Exact external WO-PTO of ACA₀ plus the finite static towers, with
both the induction-only and the Boolean strict-order conventions. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration

theorem cofinal (i : Nat) : ∃ T : Presentation, NoSearch T.index ∧
    Proven strongBase theory T ∧ (stage i).otp ≤ T.otp :=
  strong_cofinal (stage_primitive i) (derivable i)

theorem exact_delta :
    woPTO aca₀ theory = Tower.delta ∧ woPTO strongBase theory = Tower.delta := by
  have above (c : Ordinal.{0}) (h : ∀ i, (stage i).otp ≤ c) : Tower.delta ≤ c :=
    Ordinal.iSup_le_iff.mpr fun i => (Tower.increasing (Nat.lt_succ_self i)).le.trans (h i)
  have high := bounded pa_correct
  obtain ⟨T,_,d,_⟩ := cofinal 0
  constructor
  · have lub : IsLUB (spectrum aca₀ theory) Tower.delta := by
      refine ⟨high,fun b h => above b fun i => ?_⟩
      obtain ⟨U,_,p,e⟩ := cofinal i
      exact e.trans (h ⟨U,strong_sub p,rfl⟩)
    exact lub.csSup_eq ⟨_,T,strong_sub d,rfl⟩
  · have lub : IsLUB (spectrum strongBase theory) Tower.delta := by
      constructor
      · rintro _ ⟨U,p,rfl⟩
        exact high ⟨U,strong_sub p,rfl⟩
      · intro b h
        apply above b
        intro i
        obtain ⟨U,_,p,e⟩ := cofinal i
        exact e.trans (h ⟨U,p,rfl⟩)
    exact lub.csSup_eq ⟨_,T,d,rfl⟩

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.exact_delta
