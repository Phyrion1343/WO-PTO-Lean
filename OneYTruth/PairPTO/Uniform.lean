import OneYTruth.PairPTO.Primrec

/-!
# Uniform primitive recursion in the fragment parameter

Both the sparse birth-name comparator and the stage test for positive
atoms are primitive recursive jointly in all their numerical parameters.
For the order we expose layer count r+1 to exclude the empty language.
-/

namespace OneY.PairPTO.Sparse.Code

theorem uniform_seed : Primrec (fun r => data (Stage.seed r)) := by
  have h := primrec_store (α := Nat) (f := fun _ x => x) (M := fun _ => Prices.full)
    Primrec.id (Primrec.const 2) Primrec₂.right (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  exact h

theorem uniform_advance : Primrec₂ (fun r (p : Nat × Data) => advance r p.1 p.2) := by
  have sch := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Nat × Nat × Data => z.2.1) from Primrec.fst.comp Primrec.snd)
  have rest := Primrec.snd.comp sch
  have tail := Primrec.snd.comp rest
  have h := primrec_execute (α := Nat × Nat × Data) Primrec.fst (Primrec.snd.comp Primrec.snd)
    (Primrec.fst.comp sch) (Primrec.fst.comp rest) (Primrec.fst.comp tail) (Primrec.snd.comp tail)
  exact Primrec₂.mk h

theorem uniform_stage : Primrec₂ (fun r t => data (stage r t)) := by
  refine (Primrec.nat_rec uniform_seed uniform_advance).of_eq ?_
  intro r t
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance r t (Nat.rec (motive := fun _ => Data) (data (Stage.seed r)) (advance r) t) = _
    change Nat.rec (motive := fun _ => Data) (data (Stage.seed r)) (advance r) t = _ at ih
    rw [ih, stage_succ]
    exact execute_data (Source.schedule t)

variable {α : Type} [Primcodable α]

theorem uniform_edgeBy_comp {r k p i j t : α → Nat}
    (hr : Primrec r) (hk : Primrec k) (hp : Primrec p) (hi : Primrec i)
    (hj : Primrec j) (ht : Primrec t) :
    Primrec (fun z => edgeBy (r z) (k z) (p z) (i z) (j z) (t z)) := by
  have h := primrec_enabled hr (uniform_stage.comp hr ht) hk hp hi hj
  refine h.decide.of_eq ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [edgeBy, decide_eq_true_eq]
  exact enabled_data ⟨k z,p z,i z,j z⟩

theorem uniform_edgeBy : Primrec (fun z : Nat × Nat × Nat × Nat × Nat × Nat =>
    edgeBy z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) :=
  uniform_edgeBy_comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

theorem uniform_before_comp {r i j : α → Nat}
    (hr : Primrec r) (hi : Primrec i) (hj : Primrec j) (pos : ∀ a, 0 < r a) :
    Primrec (fun z => before (r z) (i z) (j z)) := by
  have d := uniform_stage.comp hr (Source.Code.primrec_publicTime.comp (Primrec.nat_max.comp hi hj))
  have test := Primrec.nat_lt.comp (primrec_pos.comp d hi) (primrec_pos.comp d hj)
  refine test.decide.of_eq ?_
  intro z
  have h := born (pos z) (max (i z) (j z))
  have l := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h
  have b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,before_iff (pos z),pos_data l,pos_data b]
  exact ⟨fun cmp => ⟨_,l,b,cmp⟩,
    fun cmp => (lt_at (x := point (pos z) (i z)) (y := point (pos z) (j z))
      (t := Source.Code.publicTime (max (i z) (j z))) l b cmp).2.2⟩

theorem uniform_before : Primrec (fun z : Nat × Nat × Nat => before (z.1+1) z.2.1 z.2.2) :=
  uniform_before_comp (Primrec.succ.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd) (fun _ => Nat.zero_lt_succ _)

theorem uniform_lt : PrimrecPred (fun z : Nat × Nat × Nat => lt (z.1+1) z.2.1 z.2.2) :=
  Primrec.eq.comp uniform_before (Primrec.const true)

end OneY.PairPTO.Sparse.Code
