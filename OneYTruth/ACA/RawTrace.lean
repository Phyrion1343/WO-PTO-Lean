import OneYTruth.ACA.RawModel

/-! Finite trace characterization of one relational primitive recursion.
The length is internal to the model, and may be nonstandard. -/
namespace OneY.PairPTO.ACA.RawModel
open Geo
open Nat.Partrec (Code)

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) (c d : Code)

private theorem rec_prefix (a n y : N) (v : R.run (.prec c d) (R.pair a n) y)
    (i : N) (le : i ≤ n) : ∃ u, R.run (.prec c d) (R.pair a i) u := by
  let q := fun j => ∃ u, R.run (.prec c d) (R.pair a j) u
  have h : Ad R.M q := by
    unfold q
    rw [R.p]
    exact R.M.ex (p := fun j u => R.run (.prec c d) (R.M.pair a j) u)
      (fun f g => R.run_def _ ((R.M.K a).pair f) g)
  have u : ∀ j, i ≤ j → q j → q i := by
    refine R.M.ind (((R.M.K i).le R.M.idFn).imp (h.imp (h.subst (R.M.K i)))) ?_ ?_
    · intro l w
      rwa [le_antisymm l (R.M.zero _)]
    · intro j ih l w
      rcases lt_or_eq_of_le l with lt|e
      · apply ih (R.M.lt_next_iff.mp lt)
        obtain ⟨v,t⟩ := w
        rw [← R.s,R.prec_succ] at t
        exact ⟨_,t.choose_spec.1⟩
      · exact e.symm ▸ w
  exact u n le ⟨_,v⟩

theorem rec_trace (a n y : N) :
    R.run (.prec c d) (R.pair a n) y ↔ ∃ z,
      R.run c a (R.lookup (R.pair z R.zero)) ∧
      R.lookup (R.pair z n) = y ∧
      ∀ i, i < n → R.run d (R.pair a (R.pair i (R.lookup (R.pair z i))))
        (R.lookup (R.pair z (R.S i))) := by
  simp only [R.get]
  constructor
  · intro h
    let q := fun i u => i ≤ n → R.run (.prec c d) (R.pair a i) u
    have qd : Bin R.M q := by
      unfold q
      rw [R.p]
      exact fun f g => (f.le (R.M.K n)).imp (R.run_def _ ((R.M.K a).pair f) g)
    have all : ∀ i, ∃ u, q i u := by
      intro i
      by_cases le : i ≤ n
      · obtain ⟨u,hu⟩ := R.rec_prefix c d a n y h i le
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun l => False.elim (le l)⟩
    obtain ⟨g,defg,ok⟩ := R.M.pick qd all
    obtain ⟨z,hz⟩ := R.M.collect defg (R.M.S n)
    have run (i : N) (l : i ≤ n) : R.run (.prec c d) (R.pair a i) (R.M.atIndex z i) := by
      rw [hz _ (R.M.lt_next_iff.mpr l)]
      exact ok i l
    refine ⟨z,?_,R.functional _ _ _ _ (run n le_rfl) h,?_⟩
    · exact (R.prec_zero _ _ _ _).mp (run _ (R.z.symm ▸ R.M.zero n))
    · intro i l
      have le : R.S i ≤ n := by rw [R.s]; exact (R.M.next _ _).mpr l
      obtain ⟨v,p,e⟩ := (R.prec_succ _ _ _ _ _).mp (run _ le)
      rwa [R.functional _ _ _ _ (run i l.le) p]
  · rintro ⟨z,b,e,f⟩
    have q : Ad R.M (fun i => i ≤ n →
        R.run (.prec c d) (R.pair a i) (R.M.atIndex z i)) := by
      rw [R.p]
      exact (R.M.idFn.le (R.M.K n)).imp (R.run_def _
        ((R.M.K a).pair R.M.idFn) ((R.M.K z).idx R.M.idFn))
    rw [← e]
    refine R.M.ind q ?_ ?_ n le_rfl
    · intro _
      rw [← R.z,R.prec_zero]
      exact b
    · intro i ih l
      have il := (R.M.next _ _).mp l
      rw [← R.s,R.prec_succ]
      exact ⟨_,ih il.le,f i il⟩

end OneY.PairPTO.ACA.RawModel
#print axioms OneY.PairPTO.ACA.RawModel.rec_trace

