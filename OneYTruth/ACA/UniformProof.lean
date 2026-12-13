import OneYTruth.ACA.UniformFormula
import OneYTruth.ACA.Derived

/-! Equivalence of the two codings wherever the first-order part is true.
Only the upper separating models and the intermediate truth theories use
this equivalence. The bounded elimination argument then applies unchanged. -/
namespace OneY.PairPTO.ACA.Second
open Calibration Ordinal Transfer

def Equivalent (f g : Nat → Formula) : Prop :=
  ∀ {N : Type} {W : Nat → N → N → Prop} {P : N → Prop},
    Transfer standard W P → ∀ (D : (N → Prop) → Prop) n, Valid W D (f n) ↔ Valid W D (g n)

namespace Uniform
variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop} (t : Transfer standard W P)
  {D : (N → Prop) → Prop} {ρ : Nat → N} {η : Nat → N → Prop}

include t

theorem index_eq {i j : Nat} (e : standard i = standard j) : W i = W j := by
  funext x y
  have u := t.truth (iff' (.rel i 0 1) (.rel j 0 1))
    (by simp [iff',arr,Fml.Pure]) (by simp [real_iff,Fml.Real,e])
    (fun k => if k = 0 then x else y)
  apply propext
  simpa [real_iff,Fml.Real] using u

theorem left_eq : W uniformLeft = W PairClause.leftIndex :=
  index_eq t (standard_uniformLeft.trans PairClause.standard_left.symm)

theorem right_eq : W uniformRight = W PairClause.rightIndex :=
  index_eq t (standard_uniformRight.trans PairClause.standard_right.symm)

theorem sym_eq (r i : Nat) : W (symbols r i) = W (PairClause.symbols r 0 0 i) := by
  match i with
  | 0 | 1 | 2 => rfl
  | 3 => exact left_eq t
  | 4 => exact right_eq t
  | 5 => rfl
  | 6 => exact index_eq t ((standard_uniformLayer _).trans (PairClause.standard_layer _).symm)
  | _+7 => rfl

theorem coded_eq (X x y : Nat) :
    (coded X x y).Real W D ρ η ↔ (PairSyntax.coded X x y).Real W D ρ η := by
  simp only [coded,PairSyntax.coded,Formula.Real,left_eq t,right_eq t]

theorem copy_eq (r : Nat) (p : Fml) :
    (copy r p).Real W D ρ η ↔ (PairSyntax.copy r p).Real W D ρ η := by
  induction p generalizing ρ with
  | eq | pred => rfl
  | rel i x y =>
    rw [copy,PairSyntax.copy]
    split
    · exact coded_eq t _ _ _
    · simp only [Formula.Real,sym_eq t]
  | neg _ ih => exact not_congr ih
  | and _ _ ih jh => exact and_congr ih jh
  | ex _ _ ih => exact exists_congr fun _ => ih

theorem wellFounded_eq :
    wellFounded.Real W D ρ η ↔ PairSyntax.wellFounded.Real W D ρ η := by
  simp only [wellFounded,PairSyntax.wellFounded,Formula.real_allSet,Formula.real_imp,
    Formula.real_all,coded_eq t]

end Uniform

theorem uniformF_eq : Equivalent uniformF F := by
  intro N W P t D n
  unfold Valid
  simp only [uniformF,F,reflection,Formula.Real,Uniform.copy_eq t,Uniform.wellFounded_eq t]

theorem uniformG_eq : Equivalent uniformG G := by
  intro N W P t D n
  have a : W (uniformStart (n+1)) = W (startIndex (n+1)) :=
    Uniform.index_eq t ((standard_uniformStart _).trans (standard_start _).symm)
  have b : W (uniformRound (n+1)) = W (roundIndex (n+1)) :=
    Uniform.index_eq t ((standard_uniformRound _).trans (standard_round _).symm)
  unfold Valid
  simp only [uniformG,G,geometric,real_noLiveSet,a,b]

theorem equivalent_exact {H J : Nat → Formula} {C : Nat → Presentation}
    (e : Equivalent H J) (u : Realized J C)
    (cof : IsLUB (Set.range fun n => (C n).otp) alpha)
    (bound : ∀ n, epsilonAbove (C n).otp ≤ alpha)
    (ns : ∀ n, NoSearch (C n).index)
    (proof : ∀ n, Proven arithmeticTruth (Set.range J) (C n)) :
    woPTO aca₀ (Set.range H) = type OneY.Numeric.GeneratedLt := by
  have v : Realized H C := fun m n h => (e m.sound _ n).mpr (u m n h)
  refine exact_of_lower (scheme_bound pa_correct v bound) cof ?_
  intro n
  apply cofinal_proofs pa_extends (ns n)
  apply complete
  intro N i W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  apply sound (proof n) base
  rintro _ ⟨k,rfl⟩
  exact (e (m.transfer (fun _ => False)) D k).mp (hyp _ ⟨k,rfl⟩)

theorem uniform_pair :
    woPTO aca₀ (Set.range uniformF) = type OneY.Numeric.GeneratedLt := by
  apply equivalent_exact uniformF_eq pair_realized pair_cofinal pair_epsilon_le _ reflection_lower
  intro n
  unfold pair
  apply Presentation.family_noSearch

theorem uniform_geom :
    woPTO aca₀ (Set.range uniformG) = type OneY.Numeric.GeneratedLt := by
  apply equivalent_exact uniformG_eq geom_realized geom_cofinal
    (fun n => (geom_epsilon_lt n).le) _ geometric_lower
  intro n
  unfold Calibration.geom
  apply Presentation.family_noSearch

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.uniform_pair
#print axioms OneY.PairPTO.ACA.Second.uniform_geom
