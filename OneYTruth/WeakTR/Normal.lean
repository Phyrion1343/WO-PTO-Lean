import OneYTruth.Gap.AuxBase
import OneYTruth.WeakTR.Transfer

/-! Numerical normalization of named models, without axioms about class names. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {c : Bool} {B : Diagram}

/-- The spare arguments of the tableau application have no semantic content. -/
def repack (B : Diagram) : Diagram :=
  { B with eqO := Eq, lt := Nat.lt, rel := fun _ u a => atStage B (u 0) (a.num 0) (a.real 0) }

def repackMap (B : Diagram) : Cover B (repack B) where
  n := id
  r := id
  c := id
  sn := surjective_id
  sr := surjective_id
  sc := surjective_id
  num _ _ := Iff.rfl
  test _ _ _ := Iff.rfl
  mem _ _ := Iff.rfl
  stage _ _ _ := Iff.rfl

theorem lawful (s : Models B (theory c)) : Lawful (repack B) := by
  have l {p} (h : Ax c p) : B.valid p := s _ h
  refine ⟨⟨fun x => l (.refl x) Val.ident,fun {x y} => l (.symm x y) Val.ident,
    fun {x y z} => l (.trans x y z) Val.ident⟩,?_,?_,eq_equivalence,?_,
    Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,lt_trichotomy,fun x => ⟨_,Nat.lt_succ_self x⟩,?_⟩
  · intro t x y z w a b
    exact (F.holds_iff _ _ _ _).mp (l (.test t x y z w) Val.ident a b)
  · intro x y X a
    exact (F.holds_iff _ _ _ _).mp (l (.mem x y X) Val.ident a)
  · rintro x _ z _ rfl rfl
    rfl
  · intro _ u v a b e f g _
    have eq : u 0 = v 0 := f _
    have m : B.holds Val.ident (sameReal (a.real 0) (a.real 0)) := by
      simp [sameReal,Frame.holds]
    have r := (F.holds_iff _ _ _ _).mp
      (l (.ext (a.num 0) (b.num 0) (a.real 0) (a.real 0) (u 0)) Val.ident (g 0) m)
    change atStage B (u 0) (a.num 0) (a.real 0) ↔ atStage B (v 0) (b.num 0) (b.real 0)
    rw [← eq,← e]
    exact r

structure Model {N R C : Type} (c : Bool) (M : Structure N R C) : Prop where
  sat : Satisfies M (theory c)
  eq : ∀ x y, M.eqN x y ↔ x = y

theorem normalize (s : Models B (theory c)) : Model c (lawful s).norm := by
  refine ⟨?_, fun _ _ => Iff.rfl⟩
  intro p h
  exact ((lawful s).valid _).mpr (((repackMap B).valid (proper_ax h)).mpr (s p h))

/-- Sufficient for a *finite proof*, by completeness. The number sort in
this test ranges over arbitrary nonempty quotients of names. -/
theorem prove {P : Presentation}
    (h : ∀ {N R C : Type} [Nonempty N] [Nonempty R] [Nonempty C]
      (M : Structure N R C), Model c M → Induct M.sets (M.test (indexOf P.index))) :
    proves c P := by
  apply (models_iff _ _).mpr
  intro B s v a
  let E := lawful s
  let m := normalize s
  let p : Form := F.numbers (inductionOn (indexOf P.index))
  let w := v.subst (Env.read 0)
  have z := (E.norm.challenge m.eq (E.env w) P).mpr (h _ m)
  have g := ((repackMap B).holds (proper_numbers _) w).mp ((E.holds p w).mp z)
  exact Claim.neg.mp (a ⟨false,0,p⟩ (by simp [target,p])) g

#print axioms normalize
#print axioms prove

end OneY.WeakTR.Source
