import OneYTruth.OmegaPTO.Project
import OneYTruth.OmegaPTO.Supply

/-! The smallest countable model order and its epsilon separation.
These statements do not assume a computable enumeration of the model. -/
namespace OmegaY.PTO
open Keys Ordinal OneY.PairPTO

def modelTypes (K r : Nat) : Set Ordinal.{0} :=
  {a | ∃ (X : Type) (_ : LinearOrder X) (_ : WellFoundedLT X), Countable X ∧
    Nonempty (Bands K r X) ∧ typeLT X = a}

noncomputable def mu (K r : Nat) : Ordinal.{0} := sInf (modelTypes K r)

theorem minimum (K r : Nat) : IsLeast (modelTypes K r) (mu K r) := by
  obtain ⟨X,o,c,w,h⟩ := finite_band_truth K r
  exact isLeast_csInf ⟨typeLT X,X,o,w,c,h,rfl⟩

variable {X : Type} [LinearOrder X] {K r : Nat}

theorem Bands.minimal [WellFoundedLT X] [Countable X] (W : Bands K r X) :
    mu K r ≤ typeLT X :=
  (minimum _ _).2 ⟨X,inferInstance,inferInstance,inferInstance,⟨W⟩,rfl⟩

def Bands.restrict (W : Bands K (r+1) X) {a b c : X} (ab : a < b) (bc : b < c)
    (h : ∀ i, i < r → W.R i (high K X) a b) : Bands K r (Set.Iio c) where
  p := ⟨a,ab.trans bc⟩
  E := ⟨b,bc⟩
  lt := ab
  R i q x y := i < r ∧ W.R i (mapKey Subtype.val q) x.val y.val
  valid := by
    rintro i q x y ⟨l,p⟩
    have s : StrictMono (Subtype.val : Set.Iio c → X) := fun _ _ t => t
    exact ⟨l,(fits_map_iff s).mp (W.valid p).2.1,(W.valid p).2.2⟩
  initial := fun i l => ⟨l,h i l⟩
  weaken := by
    rintro i q t x y ⟨l,p⟩ f e
    have s : StrictMono (Subtype.val : Set.Iio c → X) := fun _ _ t => t
    exact ⟨l,W.weaken p ((fits_map_iff s).mpr f) ((mapKey_strict s).monotone e)⟩
  reflect := by
    rintro n f k i q u fs bd ⟨_,p⟩
    have s : StrictMono (Subtype.val : Set.Iio c → X) := fun _ _ t => t
    obtain ⟨g,gs,gb,fix,inn,ends⟩ := W.reflect (Subtype.val ∘ f) k
      (s.comp fs) (fun j => bd j) p
    let v (j) : Set.Iio c := ⟨g j,(gb j).trans (f k).property⟩
    refine ⟨v,fun _ _ l => gs l,gb,fun j l => Subtype.ext (fix j l),?_,?_⟩
    · rintro j t a z ⟨l,h⟩
      rw [map_eval] at h
      refine ⟨l,?_⟩
      rw [map_eval]
      exact inn j t a z h
    · rintro j t a earlier ⟨l,h⟩
      rw [map_eval] at h
      refine ⟨l,?_⟩
      rw [map_eval]
      apply ends _ _ _ _ h
      rw [← map_eval]
      exact earlier.imp_right fun ⟨e,lt⟩ => ⟨e,mapKey_strict s lt⟩

theorem Bands.smaller (W : Bands K (r+1) X) [WellFoundedLT X] [Countable X] :
    mu K r < typein ((· < ·) : X → X → Prop) W.p := by
  obtain ⟨h,s,b,_,a⟩ := W.complete_prefix 3
  have v := W.restrict (s (show (0 : Fin 3) < 1 by decide))
    (s (show (1 : Fin 3) < 2 by decide)) (fun i l => a i l 0 1 (by decide))
  have l : mu K r ≤ typein ((· < ·) : X → X → Prop) (h 2) := v.minimal
  exact l.trans_lt ((typein_lt_typein ((· < ·) : X → X → Prop)).mpr (b 2))

theorem mu_strict (K : Nat) : StrictMono (mu K) := by
  apply strictMono_nat_of_lt_succ
  intro r
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum K (r+1)).1
  rw [← e]
  exact W.smaller.trans (typein_lt_type _ _)

theorem mu_separation (K r : Nat) :
    epsilonAbove (mu (K+1) r) < mu (K+1) (r+1) := by
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum (K+1) (r+1)).1
  rw [← e]
  exact (epsilonAbove_le W.smaller W.fixed).trans_lt (typein_lt_type _ _)

theorem pair_mu (K r : Nat) : kappa r ≤ mu (K+1) r := by
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum (K+1) r).1
  rw [← e]
  exact W.pair_bound

theorem mu_arity (K r : Nat) : mu K r ≤ mu (K+1) 1 := by
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum (K+1) 1).1
  obtain ⟨h,⟨v⟩⟩ := W.prefix r
  rw [← e]
  exact v.minimal.trans (type_set_le _)

noncomputable def scale (K : Nat) := ⨆ r : Nat, mu K (r+1)

theorem scale_lub (K : Nat) : IsLUB (Set.range (fun r => mu K (r+1))) (scale K) := by
  apply isLUB_ciSup
  exact ⟨mu (K+1) 1,by rintro _ ⟨r,rfl⟩; exact mu_arity K _⟩

theorem scale_jump (K : Nat) : epsilonAbove (scale K) < scale (K+1) := by
  have l : scale K ≤ mu (K+1) 1 := by
    apply (scale_lub _).2
    rintro _ ⟨r,rfl⟩
    exact mu_arity K _
  have t := epsilonAbove_le (l.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)
  exact (t.trans_lt (mu_separation K 1)).trans_le ((scale_lub _).1 ⟨1,rfl⟩)

theorem oneY_le (K : Nat) : type OneY.Numeric.GeneratedLt ≤ scale (K+1) := by
  apply kappa_lub.2
  rintro _ ⟨r,rfl⟩
  exact (pair_mu K _).trans ((scale_lub _).1 ⟨r,rfl⟩)

end OmegaY.PTO
#print axioms OmegaY.PTO.mu_separation
#print axioms OmegaY.PTO.scale_jump
#print axioms OmegaY.PTO.oneY_le