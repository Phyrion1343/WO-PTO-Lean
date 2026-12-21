import OneYTruth.WeakTR.Program
import OneYTruth.WeakTR.Truth

/-! Eliminate the finitely many arithmetic assumptions by checking certificates along the branch. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open scoped Classical
open Second.Formula
variable {b : Bool} {A : Presentation}

/-- The output theory proves totality, bit range, linearity and induction
for one concrete program, without the temporary arithmetic sentences. -/
theorem guarded (ns : NoSearch A.index) (d : withTruth b A) :
    ∃ T : Presentation, NoSearch T.index ∧ strong b T ∧ A.otp ≤ T.otp := by
  obtain ⟨s,fin,u,pr⟩ := finite_truth d
  obtain ⟨Q,p,⟨g,t⟩,r⟩ := Raw.finite_check Raw.certified_relation s fin Raw.PR.id
  let P : Raw.Pred := fun R x => Q R (R.pair x R.zero)
  have test : Raw.PRPred P := p.pre (Raw.PR.id.pair Raw.PR.zero)
  have facts : Raw.AllFacts s standard := fun _ h => (u h).2
  have full := Raw.compare_contains (P:=P) A ⟨g,fun x m => t x _ m facts⟩
  obtain ⟨c,hc,h⟩ := Raw.kb_pr (Raw.active_pr A ns test)
  have eq {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) : W (indexOf (Raw.bit c)) = Raw.compare A P R := by
    funext x y
    apply propext
    rw [R.test]
    change R.run (Raw.bit c) _ R.one ↔ _
    simp only [R.bit_iff c hc,h,R.left_pair,R.right_pair,Raw.compare]
  let S := RawModel.standardModel
  letI : IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)) :=
    Raw.standard_wellorder A ns test
  have run (x y) : (Raw.bit c).eval (Nat.pair x y) =
      Part.some (if Raw.compare A P S x y then 1 else 0) := by
    have tr := S.test (Raw.bit c) x y
    rw [eq S] at tr
    apply Part.eq_some_iff.mpr
    split
    · next e => exact tr.mp e
    · next e => exact (S.bit_output c hc (S.pair x y)).resolve_right (mt tr.mpr e)
  let T : Presentation := ⟨Raw.bit c,Raw.compare A P S,run,
    inferInstanceAs (IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)))⟩
  refine ⟨T,Raw.bit_noSearch hc,?_,Geo.GuardKB.type_lower _ _ _ _ full⟩
  apply prove_strong
  intro J hm
  let E := lawful hm
  let N := E.Num
  let W := E.norm.test
  let D := E.norm.sets
  letI : Nonempty N := ⟨E.num 0⟩
  have m : ModelOf paBase W D := (normalize hm).base
  obtain ⟨O,order,z,succ,pred,_⟩ := m.pa
  obtain ⟨U,hu⟩ := m.existsSet
  obtain ⟨l,zero,R,_⟩ := RawModel.of_raw O order z succ pred (m.ti_with hu)
  have lin : IsStrictTotalOrder N (W (indexOf (Raw.bit c))) := by
    rw [eq R]
    exact Geo.GuardKB.internal_strict (Raw.admissible R (Raw.active_pr A ns test))
      (Raw.len_fn R) (fun f b => Raw.digit_fn R f b)
  have bits : Valid W D (boolean (Raw.bit c)) := by
    intro ρ η _
    simp [boolean,Real]
    intro x
    refine ⟨R.zero,(R.zero_graph _ _).mpr rfl,R.S R.zero,(R.succ_graph _ _).mpr rfl,?_⟩
    rw [R.graph,R.graph]
    exact fun a => (R.bit_output c hc x).resolve_left a
  have ti : Induct D (W (indexOf (Raw.bit c))) := by
    intro Y hy prog
    obtain ⟨l',zero',B,hB⟩ := RawModel.of_raw O order z succ pred (m.ti_with hy)
    have tB : Geo.TI B.M (W (indexOf (Raw.bit c))) := by
      rw [eq B]
      apply Raw.compare_ti A ns test
      rintro ⟨f,_,path⟩
      have all : Raw.AllFacts s W := by
        apply r B f B.zero
        intro k
        obtain ⟨x,q,b,a⟩ := path k
        exact ⟨x,b,a,q⟩
      have good : ∀ p ∈ s, Valid W D p := by
        intro p mem ρ η _
        exact (p.forget_real (u mem).1 W D (fun _ => False) ρ η).mpr (all p mem ρ)
      have ind := sound_plus hm pr good
      intro Z hz
      rw [Geo.Ad,hB] at hz
      exact ind Z (m.closed hy hz)
    have y : Geo.Ad B.M Y := by
      rw [Geo.Ad,hB]
      exact Definable.predicate W Y
    exact tB Y y prog

  intro ρ η hη
  exact ⟨bits ρ η hη,linear_valid lin ρ η hη,induction_valid ti ρ η hη⟩

theorem guard_bound (ns : NoSearch A.index) (d : withTruth b A) : A.otp ≤ pto b := by
  obtain ⟨T,_,p,l⟩ := guarded ns d
  exact l.trans (otp_le (forget p))

theorem family_bound (d : ∀ m, withTruth b (History.program m)) : rho point ≤ pto b :=
  lower_iff.mpr fun m => by
    obtain ⟨T,_,p,l⟩ := guarded (History.noSearch m) (d m)
    exact ⟨T,forget p,(History.strict m).trans_le l⟩

#print axioms guarded
#print axioms family_bound

end OneY.WeakTR.Source
