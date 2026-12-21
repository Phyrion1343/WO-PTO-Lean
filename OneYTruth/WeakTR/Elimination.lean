import OneYTruth.WeakTR.RealWellOrder

/-! Conservativity for well-ordering claims. All three sorts may have nonstandard names, and the order code can be any internally recognized well-order. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

theorem model (A : Numbers B) : Source.Model true (universeOf A) := by
  let M := universeOf A
  letI : Nonempty (Code A) := ⟨⟨_,empty_code s A⟩⟩
  have incl (p) (h : M.sets p) : B.sets p := by
    obtain ⟨r,e⟩ := h
    exact ⟨r.val,e⟩
  have e : ∀ x y, M.eqN x y ↔ x = y := s.eq
  refine ⟨?_,s.eq⟩
  intro φ h
  change M.valid φ
  change Ax true φ at h
  cases h with
  | refl => exact fun v => (s.eq _ _).mpr rfl
  | symm x y => exact fun v h => (s.eq _ _).mpr ((s.eq _ _).mp h).symm
  | trans x y z => exact fun v h g => (s.eq _ _).mpr (((s.eq _ _).mp h).trans ((s.eq _ _).mp g))
  | test t i j k l =>
    intro v a b
    rw [F.holds_iff,read_tst,read_tst,(e _ _).mp a,(e _ _).mp b]
  | mem i j k =>
    intro v a
    rw [F.holds_iff,read_bit,read_bit,(e _ _).mp a]
  | ext i j X Y Z =>
    intro v a u
    rw [F.holds_iff,read_occ,read_occ,(e _ _).mp a]
    have k : B.read (v.real X).val = B.read (v.real Y).val := by
      funext n
      exact propext ((F.holds_iff M _ _ _).mp (u n))
    change (v.ord Z).val _ (obj A (v.real X).val) ↔ (v.ord Z).val _ (obj A (v.real Y).val)
    rw [(obj_ext _).mpr k]
  | arithmetic a =>
    apply (M.valid_numbers e _).mpr
    intro ρ η d
    have u := (pa_correct _ a).1
    have b := A.model.base _ (.number a) ρ η (fun i => incl _ (d i))
    exact (Formula.forget_real _ u M.test M.sets (fun _ => False) ρ η).mpr
      ((Formula.forget_real _ u B.test B.sets (fun _ => False) ρ η).mp b)
  | natInd =>
    exact (M.valid_numbers e _).mpr (induction_valid fun p h => A.nat_induct p (incl _ h))
  | sets i j l f => exact fun v => bit_comp s v i j l f
  | classes i j k l f => exact fun v => class_comp s v i j k l f
  | recurs l f => exact fun v => Stages.recurs s v l f
  | global => exact Choice.global s

end Inner

theorem remove_order {P : Presentation} (p : proves true P) : proves false P := by
  apply prove
  intro N R O _ _ _ B s
  obtain ⟨A⟩ := s.arithmetic
  letI : Nonempty (Inner.Code A) := ⟨⟨_,Inner.empty_code s A⟩⟩
  exact Inner.as_model s (Inner.model s A) p

theorem same_proofs (P : Presentation) : proves true P ↔ proves false P :=
  ⟨remove_order,add_order⟩

theorem same_pto : pto true = pto false :=
  le_antisymm (pto_le fun _ h => otp_le (remove_order h)) sandwich

#print axioms Inner.model
#print axioms same_proofs
#print axioms same_pto

end OneY.WeakTR.Source
