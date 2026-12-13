import TBMS.PTO.FormulaDescent
import TBMS.PTO.FormulaExact

/-! Sandwich the individual fragment spectra and take their suprema.
No exact calibration of any one fragment is needed. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Ordinal
noncomputable section

theorem bounds (d : Nat) :
    Tower.rank (d+1) ≤ woPTO strongBase {scheme d} ∧
    woPTO strongBase {scheme d} ≤ woPTO aca₀ {scheme d} ∧
    woPTO aca₀ {scheme d} ≤ epsilonAbove (Tower.rank (d+1)) := by
  obtain ⟨T,_,p,g⟩ := fragment_lower d
  have sub : spectrum strongBase {scheme d} ⊆ spectrum aca₀ {scheme d} := by
    rintro _ ⟨U,h,rfl⟩
    exact ⟨U,strong_sub h,rfl⟩
  have b : BddAbove (spectrum aca₀ {scheme d}) := ⟨_,fragment_upper d⟩
  have m : T.otp ∈ spectrum strongBase {scheme d} := ⟨T,p,rfl⟩
  exact ⟨g.trans (le_csSup (b.mono sub) m),csSup_le_csSup b ⟨_,m⟩ sub,
    csSup_le ⟨_,sub m⟩ (fragment_upper d)⟩

theorem sup_fragments :
    (⨆ d, woPTO aca₀ {scheme d}) = Tower.delta ∧
    (⨆ d, woPTO strongBase {scheme d}) = Tower.delta := by
  have a : (⨆ d, woPTO aca₀ {scheme d}) ≤ Tower.delta :=
    Ordinal.iSup_le_iff.mpr fun d => (bounds d).2.2.trans (Tower.epsilon_le _)
  have b : (⨆ d, woPTO strongBase {scheme d}) ≤ ⨆ d, woPTO aca₀ {scheme d} :=
    Ordinal.iSup_le_iff.mpr fun d => (bounds d).2.1.trans (Ordinal.le_iSup _ d)
  have c : Tower.delta ≤ ⨆ d, woPTO strongBase {scheme d} :=
    Ordinal.iSup_le_iff.mpr fun d => (Tower.increasing (Nat.lt_succ_self d)).le.trans
      ((bounds d).1.trans (Ordinal.le_iSup _ d))
  exact ⟨le_antisymm a (c.trans b),le_antisymm (b.trans a) c⟩

end
end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.sup_fragments

