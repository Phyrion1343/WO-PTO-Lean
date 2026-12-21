import OneYTruth.WeakTR.Extensional

/-! The definable classes supply a full three-sorted Henkin model of the theory without choice. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

variable (s : Basis B)
include s

theorem classes_nonempty : Nonempty (Subtype (Closed B)) := by
  obtain ⟨E,h⟩ := inhabited s
  exact ⟨⟨E,h.closed⟩⟩

theorem expand_model : Model false (small B) := by
  let M := small B
  letI := classes_nonempty s
  obtain ⟨A⟩ := s.arith
  have e : ∀ x y, M.eqN x y ↔ x = y := s.eq
  refine ⟨?_,s.eq⟩
  intro φ h
  change M.valid φ
  change Ax false φ at h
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
    apply (v.ord Z).property.respect s
    funext n
    exact propext ((F.holds_iff M _ _ _).mp (u n))
  | arithmetic a =>
    exact (M.valid_numbers e _).mpr (A.model.base _ (.number a))
  | natInd => exact (M.valid_numbers e _).mpr (A.model.base _ .induction)
  | sets i X l f =>
    intro v
    rw [F.compre,F.ex_set]
    obtain ⟨r,a⟩ := real_comp s v i l
    refine ⟨r,fun k => (F.holds_iff _ _ _ _).mpr ?_⟩
    have t := F.fresh_set M {v with num := update v.num i k} r f
    refine Iff.trans ?_ t.symm
    simpa only [Frame.holds,Frame.atom,update_self] using (Iff.of_eq (congrFun a k) :
      M.mem k r ↔ M.holds {v with num := update v.num i k} _)
  | classes i X Z l f =>
    intro v
    apply (read_collect _ _ _ _ _ _).mpr
    exact ⟨⟨_,class_comp s v i X l⟩,fun k Y =>
      (F.fresh_ord M ⟨update v.num i k,update v.real X Y,v.ord⟩ _ f).symm⟩
  | recurs l f => exact fun v => tr s v l f
  | global a => contradiction

#print axioms expand_model
end Flat

end OneY.WeakTR.Source
