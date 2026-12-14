import OneYTruth.Gap.AuxComparePair

/-! The two interpretations agree also on partial programs. The
recursive step is an induction on the model's own numbers. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Nat.Partrec (Code)
namespace Compare

variable {M : Type} {W : ℕ → M → M → Prop}
  {Γ : Ctx N R O X} {u v w : X → N}

namespace Other
variable (C : Other B W) (A : SetTree.Arithmetic B.test B.sets)
  [Nonempty N] [Nonempty O] [LinearOrder O] (h : Good B S)
include h

theorem rec_eq (c d : Code)
    (f : ∀ x y, A.raw.run c x y ↔ C.raw.run c (C.e x) (C.e y))
    (g : ∀ x y, A.raw.run d x y ↔ C.raw.run d (C.e x) (C.e y)) (x i y : N) :
    A.raw.run (.prec c d) (A.raw.pair x i) y ↔
      C.raw.run (.prec c d) (C.raw.pair (C.e x) (C.e i)) (C.e y) := by
  let R := Code.prec c d
  have defn : B.sets (fun i => ∀ y, A.raw.run R (A.raw.pair x i) y ↔
      C.raw.run R (C.raw.pair (C.e x) (C.e i)) (C.e y)) := by
    refine close h ?_
    intro X Γ i k
    refine allN ?_
    intro Y Δ π m y l
    exact (source A h R (Term.const x) (m.num k) l).iff (C.paired R (Term.const x) (m.num k) l)
  refine A.nat_induct _ defn ?_ i y
  intro z ih w
  unfold R at *
  rcases A.pred z with rfl|⟨n,rfl⟩
  · rw [A.raw.prec_zero,C.zero_eq A,C.raw.prec_zero,f]
  rw [C.succ_eq A,A.raw.prec_succ,C.raw.prec_succ,C.e.surjective.exists]
  exact exists_congr fun a => and_congr (ih n (A.lt_succ n) a)
    (by rw [g,C.pair A h,C.pair A h])

theorem run (c : Code) (x y : N) :
    A.raw.run c x y ↔ C.raw.run c (C.e x) (C.e y) := by
  induction c generalizing x y with
  | zero => rw [A.raw.zero_eq,C.raw.zero_eq,← C.zero_eq A,C.e.injective.eq_iff]
  | succ => rw [A.raw.succ_eq,C.raw.succ_eq,← C.succ_eq A,C.e.injective.eq_iff]
  | left => rw [A.raw.left_eq,C.raw.left_eq,← C.left A h,C.e.injective.eq_iff]
  | right => rw [A.raw.right_eq,C.raw.right_eq,← C.right A h,C.e.injective.eq_iff]
  | pair c d f g =>
    rw [A.raw.pair_eq,C.raw.pair_eq,C.e.surjective.exists]
    refine exists_congr fun a => ?_
    rw [C.e.surjective.exists]
    exact exists_congr fun b => by rw [f,g,← C.pair A h,C.e.injective.eq_iff]
  | comp c d f g =>
    rw [A.raw.comp_eq,C.raw.comp_eq,C.e.surjective.exists]
    exact exists_congr fun a => by rw [g,f]
  | prec c d f g =>
    obtain ⟨a,i,rfl⟩ : ∃ a i, A.raw.pair a i = x := ⟨_,_,A.raw.pair_unpair x⟩
    rw [C.pair A h]
    exact C.rec_eq A h c d f g a i y
  | rfind' c f =>
    obtain ⟨a,i,rfl⟩ : ∃ a i, A.raw.pair a i = x := ⟨_,_,A.raw.pair_unpair x⟩
    rw [C.pair A h,A.raw.rfind_eq,C.raw.rfind_eq,C.lt,← C.zero_eq A,f,C.pair A h,
      C.e.surjective.forall]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => ?_))
    rw [C.lt,C.lt,C.e.surjective.exists]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun b => ?_))
    rw [f,C.pair A h,C.e.injective.ne_iff]

include A in
theorem agreement (t : ℕ) (x y : N) : W t (C.e x) (C.e y) ↔ B.test t x y := by
  obtain ⟨c,rfl⟩ : ∃ c : Code, indexOf c = t := ⟨Denumerable.ofNat Code t,
    Denumerable.encode_ofNat _⟩
  rw [C.raw.test,A.raw.test,C.run A h,C.pair A h,C.succ_eq A,C.zero_eq A]

#print axioms agreement
end Other
end Compare
end OmegaY.PTO.Gap.Aux
