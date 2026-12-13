import OneYTruth.ACA.GeoChoice

/-! Finite tabulation in the internal number structure. This is needed
even when only the standard tuple constructors are used in a proof. -/
namespace OneY.PairPTO.ACA.Geo
variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}

theorem Fn.choose {f g : N → N} {p : N → Prop} [DecidablePred p]
    (hp : Ad M p) (hf : Fn M f) (hg : Fn M g) :
    Fn M (fun i => if p i then f i else g i) := by
  apply M.graph
  intro u v hu hv
  change Fn M u at hu
  change Fn M v at hv
  have q := hp.subst hu
  apply ((q.imp ((hf.comp hu).eq hv)).and (q.neg.imp ((hg.comp hu).eq hv))).of_eq
  intro i
  by_cases e : p (u i) <;> simp [e]

theorem Model.collect (M : Model N) {f : N → N} (hf : Fn M f) (n : N) :
    ∃ c, ∀ i, i < n → M.atIndex c i = f i := by
  have test : Ad M (fun n => ∃ c, ∀ i, i < n → M.atIndex c i = f i) := by
    apply M.ex (p := fun n c => ∀ i, i < n → M.atIndex c i = f i)
    intro u v hu hv
    apply M.all (p := fun j i => i < u j → M.atIndex (v j) i = f i)
    intro j i hj hi
    exact (hi.lt (hu.comp hj)).imp (((hv.comp hj).idx hi).eq (hf.comp hi))
  refine M.ind test ⟨0,fun i e => (not_lt_of_ge (M.zero i) e).elim⟩ ?_ n
  rintro j ⟨a,ha⟩
  obtain ⟨b,hb,h⟩ := M.append a j (f j)
  refine ⟨b,fun i l => ?_⟩
  rcases M.cleave l with lt | rfl
  · exact (h i lt).trans (ha i lt)
  · exact hb

theorem Model.stable (M : Model N) {f : N → N} (hf : Fn M f) (a : N)
    (step : ∀ i, a ≤ i → f (M.S i) = f i) (t : N) (ht : a ≤ t) : f t = f a := by
  have test : Ad M (fun i => a ≤ i → f i = f a) :=
    ((M.K a).le M.idFn).imp (hf.eq (M.K (f a)))
  refine M.ind test ?_ ?_ t ht
  · intro h
    rw [le_antisymm h (M.zero a)]
  · intro i ih h
    rcases lt_or_eq_of_le h with l | e
    · have ai := M.lt_next_iff.mp l
      rw [step i ai,ih ai]
    · rw [e]

end OneY.PairPTO.ACA.Geo
