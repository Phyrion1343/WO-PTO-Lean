import OneYTruth.ACA.UniformProof
import OneYTruth.ACA.GuardStrict

/-! A second convention requires the theory itself to prove totality
with Boolean output and strict linearity in addition to induction. -/
namespace OneY.PairPTO.ACA.Second
open Calibration Formula Ordinal
open Nat.Partrec (Code)
open scoped Classical

def linearOn (r : Nat) : Formula :=
  .and (all 0 (.neg (.rel r 0 0)))
    (.and (all 0 (all 1 (all 2 (.imp (.rel r 0 1) (.imp (.rel r 1 2) (.rel r 0 2))))))
      (all 0 (all 1 (.imp (.neg (.rel r 0 1)) (.imp (.neg (.rel r 1 0)) (.eq 0 1))))))

def boolean (c : Code) : Formula :=
  all 0 (.ex 1 (.ex 2 (.and (.rel Raw.zeroIndex 0 1) (.and (.rel Raw.succIndex 1 2)
    (.imp (.neg (.rel (Raw.runIndex c) 0 1)) (.rel (Raw.runIndex c) 0 2))))))

def strongWO (c : Code) : Formula :=
  .and (boolean c) (.and (linearOn (indexOf c)) (wo c))

def strongBase := calculus (Base paBase) strongWO

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {Γ : Set Formula} {A : Presentation}

theorem linear_valid {r : Nat} (a : IsStrictTotalOrder N (W r)) : Valid W D (linearOn r) := by
  intro ρ η _
  simp [linearOn,Real]
  exact ⟨a.irrefl,a.trans,a.trichotomous⟩

theorem strong_sub (p : Proven strongBase Γ A) : Proven aca₀ Γ A := by
  apply complete
  intro N i W D _ base hyp ρ η h
  exact (sound p base hyp ρ η h).2.2

theorem strong_upper (H : Nat → Formula)
    (h : alpha ∈ upperBounds (spectrum aca₀ (Set.range H))) :
    alpha ∈ upperBounds (spectrum strongBase (Set.range H)) := by
  rintro _ ⟨T,d,rfl⟩
  exact h ⟨T,strong_sub d,rfl⟩

theorem strong_cofinal (ns : NoSearch A.index) (d : Proven arithmeticTruth Γ A) :
    ∃ T, NoSearch T.index ∧ Proven strongBase Γ T ∧ A.otp ≤ T.otp := by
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
  apply complete
  intro N i W D non base hyp
  let m : ModelOf rawBase W D := by
    refine ⟨non,?_⟩
    intro φ a
    apply base
    cases a with
    | number e => exact .number (pa_extends e)
    | induction => exact .induction
    | comp a b => exact .comp a b
  obtain ⟨O,order,z,succ,pred⟩ := m.raw
  obtain ⟨U,hu⟩ := non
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
      have val : Valid W D (inductionOn (indexOf A.index)) :=
        sound pr m.base (fun q e => e.elim (hyp q) (good q))
      have ind := (real_inductionOn _ _ _).mp
        (val (fun _ => O.zero) (fun _ => U) (fun _ => hu))
      intro Z hz
      rw [Geo.Ad,hB] at hz
      exact ind Z (m.closed hy hz)
    have y : Geo.Ad B.M Y := by
      rw [Geo.Ad,hB]
      exact Definable.predicate W Y
    exact tB Y y prog
  intro ρ η hη
  exact ⟨bits ρ η hη,linear_valid lin ρ η hη,induction_valid ti ρ η hη⟩

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.strong_cofinal
