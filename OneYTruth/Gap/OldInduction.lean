import OneYTruth.Gap.Recode

/-!
# Internal natural numbers in the head

Identifying the zero and successor needs only the common order and
the named number set. No external well-order is assumed.
-/
namespace OmegaY.PTO.Gap.Thin.OldInduction
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct _root_.OmegaY.PTO.Gap.Thin.Canonical

variable {U : Type} {V : ℕ → U → U → Prop}
  (H : HeadData V) (F : Frame V (fun _ => True)) (R : Raw (Tests V))
  (zero : ∀ x, ¬Tests V lessIndex x R.zero)
  (step : ∀ i j, ¬Tests V lessIndex j (R.S i) ↔ Tests V lessIndex i j)

def old (H : HeadData V) (i : Num V) : Old V := ⟨i.val,H.num_old i⟩

theorem down (x : Num V) (t : Old V) (m : Mem (part V) t (old H x)) :
    NatObj V t.val := (H.numbers _).mpr (omega_sub H _ ((H.numbers _).mp x.property) _ m)

theorem old_inj : Function.Injective (old H) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Old V => x.val) h)

include F zero in
theorem ozero (x : Num V) : Index.Zero (part V) (old H x) ↔ x = R.zero := by
  have empty : Index.Zero (part V) (old H R.zero) := by
    intro t m
    exact zero ⟨_,down H _ t m⟩ ((F.order _ _).mp m)
  exact ⟨fun h => old_inj H (Image.ext H.model fun t => iff_of_false (h t) (empty t)),
    fun h => h.symm ▸ empty⟩

include F step in
theorem osucc (x y : Num V) :
    Check.Succ (part V) (old H x) (old H y) ↔ y = R.S x := by
  letI := numOrder H
  have ord (u v : Num V) : Tests V lessIndex u v ↔ u < v := (F.order u v).symm
  have cut (u : Num V) : u < R.S x ↔ u < x ∨ u = x := by
    have e := step x u
    rw [ord,ord] at e
    rw [← le_iff_lt_or_eq,← not_lt,← e,not_not]
  have succ : Check.Succ (part V) (old H x) (old H (R.S x)) := by
    intro t
    by_cases h : NatObj V t.val
    · let i : Num V := ⟨_,h⟩
      have eq : old H i = t := rfl
      rw [← eq,(old_inj H).eq_iff]
      exact cut i
    refine iff_of_false (fun m => h (down H _ t m)) ?_
    rintro (m|rfl)
    · exact h (down H _ t m)
    · exact h x.property
  exact ⟨fun h => old_inj H (Image.ext H.model fun t => (h t).trans (succ t).symm),
    fun h => h.symm ▸ succ⟩

end OmegaY.PTO.Gap.Thin.OldInduction
