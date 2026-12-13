import OneYTruth.ACA.Schemes
import OneYTruth.ACA.SecondComplete

/-! Passage from a two-sorted model to its principal collections of
arithmetically definable sets, with one arbitrary set parameter. -/
namespace OneY.PairPTO.ACA.Second
open Formula Function Calibration

def liftF : Fml → Formula
  | .eq i j => .eq i j
  | .rel r i j => .rel r i j
  | .pred i => .mem i 0
  | .neg f => .neg (liftF f)
  | .and f g => .and (liftF f) (liftF g)
  | .ex x f => .ex x (liftF f)

theorem lift_arith (f : Fml) : (liftF f).arith := by
  induction f <;> simp_all [liftF, arith]

theorem lift_fresh (f : Fml) : ¬ (liftF f).free true 1 := by
  induction f <;> simp_all [liftF, free]

theorem lift_pure (f : Fml) (p : f.Pure) :
    (liftF f).firstOrder ∧ (liftF f).forget = f := by
  induction f <;> simp_all [liftF,firstOrder,forget,Fml.Pure]

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {B : Set Formula} {P : N → Prop}

theorem lift_real (f : Fml) (ρ : Nat → N) (η : Nat → N → Prop) :
    (liftF f).Real W D ρ η ↔ f.Real W (η 0) ρ := by
  induction f generalizing ρ with
  | eq | rel | pred => rfl
  | neg _ ih => exact not_congr (ih ρ)
  | and _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | ex _ _ ih => exact exists_congr fun _ => ih _

structure ModelOf (B : Set Formula) (W : Nat → N → N → Prop)
    (D : (N → Prop) → Prop) : Prop where
  existsSet : ∃ A, D A
  base : ∀ p, Base B p → Valid W D p

namespace ModelOf
variable (h : ModelOf B W D)
include h in
theorem closed (hp : D P) {A} (ha : Definable W P A) : D A := by
  obtain ⟨f,ρ,x,u⟩ := ha
  obtain ⟨Y,hY,e⟩ := h.base _ (.comp (x:=x) (X:=1) (lift_arith f) (lift_fresh f))
    ρ (fun _ => P) (fun _ => hp)
  rw [real_all] at e
  have eq : Y = A := by
    funext a
    apply propext
    have t := e a
    simp only [Real, real_imp, update_self, lift_real, update_of_ne (by decide : 0 ≠ 1)] at t
    exact (Iff.intro t.1 t.2).trans (u a).symm
  exact eq ▸ hY

theorem transfer (m : ModelOf numberTruth W D) (P : N → Prop) :
    Transfer standard W P := by
  refine ⟨standard_names,?_⟩
  intro f pf t ρ
  obtain ⟨U,a⟩ := m.existsSet
  obtain ⟨q,e⟩ := lift_pure f pf
  have v := m.base _ (.number (p:=liftF f) ⟨q,by rw [e]; exact t⟩) ρ
    (fun _ => U) (fun _ => a)
  have u := ((liftF f).forget_real q W D P ρ (fun _ => U)).mp v
  rwa [e] at u

variable [Nonempty N]
include h in
theorem ti : Induct D (W lessIndex) := by
  obtain ⟨U,a⟩ := h.existsSet
  exact (real_inductionOn _ _ _).mp
    (h.base _ .induction (fun _ => Classical.arbitrary N) (fun _ => U) (fun _ => a))

include h in
theorem ti_with (hp : D P) : Induct (Definable W P) (W lessIndex) :=
  fun _ ha => h.ti _ (h.closed hp ha)

theorem geometric_ti (m : ModelOf numberTruth W D) (n : Nat)
    (v : Valid W D (G n)) : Induct D (W (indexOf (geom n).index)) := by
  intro A ha
  have a := Definable.predicate W A
  have u : Valid W (Definable W A) (geometric (n+1)) := by
    apply (valid_noLiveSet a _ _).mpr
    rintro ⟨Y,y,g⟩
    exact (valid_noLiveSet ha _ _).mp v ⟨Y,m.closed ha y,g⟩
  exact (geometric_iff (m.transfer A) (m.ti_with ha) n).mp u A a

end ModelOf

theorem geometric_lower (n : Nat) : Proven arithmeticTruth (Set.range G) (geom n) := by
  apply complete
  intro N i W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  exact induction_valid (m.geometric_ti n (hyp _ ⟨n,rfl⟩))

theorem geometric_truth_pto :
    woPTO arithmeticTruth (Set.range G) = Ordinal.type OneY.Numeric.GeneratedLt :=
  exact_of_lower upper_truth.2 geom_cofinal fun n => ⟨geom n,geometric_lower n,le_rfl⟩

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.geometric_truth_pto
