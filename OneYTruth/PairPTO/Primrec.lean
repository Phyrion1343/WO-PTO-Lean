import OneYTruth.PairPTO.PrimrecStage
import OneYTruth.PairPTO.PrimrecCopy

/-!
# Primitive recursive presentation of the original canonical order

The algorithm computes the stage at an explicit common birth bound.
The underlying immutable-name order agrees there with the faster
early-exit Boolean comparator. Positive atoms may still be added
after this stage, so their presentation uses a stage parameter.
-/

namespace OneY.PairPTO.Sparse.Code

variable {α : Type} [Primcodable α]

theorem primrec_pos : Primrec₂ pos :=
  (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

theorem primrec_price {A : α → Data} {i x y : α → Nat}
    (hA : Primrec A) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => price (A z) (i z) (x z) (y z)) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
    ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.snd.comp hA)) hi) hx) hy

theorem primrec_enabled {A : α → Data} {r k p c u : α → Nat}
    (hr : Primrec r) (hA : Primrec A) (hk : Primrec k) (hp : Primrec p)
    (hc : Primrec c) (hu : Primrec u) :
    PrimrecPred (fun z => enabled (r z) (A z) (k z) (p z) (c z) (u z)) := by
  have hw := Primrec.fst.comp hA
  have pp := primrec_pos.comp hA hp
  have pc := primrec_pos.comp hA hc
  have pu := primrec_pos.comp hA hu
  exact (Primrec.nat_lt.comp hk hr).and ((Primrec.nat_lt.comp hp hw).and
    ((Primrec.nat_lt.comp hc hw).and ((Primrec.nat_lt.comp hu hw).and
    ((Primrec.nat_lt.comp pc pu).and
      (Primrec.nat_le.comp (Primrec.succ.comp pp) (primrec_price hA hk pc pu))))))

theorem primrec_insert {A : α → Data} {c u x : α → Nat}
    (hA : Primrec A) (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => insert (A z) (c z) (u z) (x z) := by
  have hw := Primrec.fst.comp hA
  have px := primrec_pos.comp hA hx
  exact Primrec.ite (Primrec.nat_lt.comp hx hw)
    (Primrec.ite (Primrec.nat_lt.comp px hc) px
      (Primrec.nat_add.comp px (Primrec.nat_sub.comp hu hc)))
    (Primrec.nat_add.comp hc (Primrec.nat_sub.comp hx hw))

theorem primrec_tab {β : Type} [Primcodable β] {n : α → Nat} {f : α → Nat → β}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun z => tab (n z) (f z) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

theorem primrec_store {r n : α → Nat} {f : α → Nat → Nat} {M : α → Prices}
    (hr : Primrec r) (hn : Primrec n) (hf : Primrec₂ f)
    (hM : Primrec (fun z : ((α × Nat) × Nat) × Nat =>
      M z.1.1.1 z.1.1.2 z.1.2 z.2)) :
    Primrec fun z => store (r z) (n z) (f z) (M z) := by
  unfold store
  refine hn.pair ((primrec_tab hn hf).pair ?_)
  apply primrec_tab hr
  apply Primrec₂.mk
  apply primrec_tab (hn.comp Primrec.fst)
  apply Primrec₂.mk
  apply primrec_tab (hn.comp (Primrec.fst.comp Primrec.fst))
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    hM (Primrec.const 0)

theorem primrec_execute {A : α → Data} {r k p c u : α → Nat}
    (hr : Primrec r) (hA : Primrec A) (hk : Primrec k) (hp : Primrec p)
    (hc : Primrec c) (hu : Primrec u) :
    Primrec fun z => execute (r z) (A z) (k z) (p z) (c z) (u z) := by
  have pp := primrec_pos.comp hA hp
  have pc := primrec_pos.comp hA hc
  have pu := primrec_pos.comp hA hu
  unfold execute
  refine Primrec.ite (primrec_enabled hr hA hk hp hc hu) ?_ hA
  refine primrec_store (M := fun z => Sparse.copy (price (A z)) (pos (A z) (c z))
      (pos (A z) (u z)) (k z) (pos (A z) (p z)))
    (f := fun z => insert (A z) (pos (A z) (c z)) (pos (A z) (u z))) hr
    (Primrec.nat_add.comp (Primrec.fst.comp hA) (Primrec.nat_sub.comp pu pc)) ?_ ?_
  · exact Primrec₂.mk (primrec_insert (hA.comp Primrec.fst) (pc.comp Primrec.fst)
      (pu.comp Primrec.fst) Primrec.snd)
  · have project : Primrec (fun z : ((α × Nat) × Nat) × Nat => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have h := primrec_copy (α := ((α × Nat) × Nat) × Nat) (M := fun z => price (A z.1.1.1))
      (fun h₁ h₂ h₃ => primrec_price (hA.comp project) h₁ h₂ h₃)
      (pc.comp project) (pu.comp project) (hk.comp project) (pp.comp project)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd
    exact h

def advance (r t : Nat) (A : Data) : Data :=
  let a := Source.schedule t
  execute r A a.k a.p a.c a.u

theorem primrec_advance (r : Nat) : Primrec₂ (advance r) := by
  have sch := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Nat × Data => z.1) from Primrec.fst)
  have rest := Primrec.snd.comp sch
  have tail := Primrec.snd.comp rest
  have h := primrec_execute (α := Nat × Data) (Primrec.const r) Primrec.snd (Primrec.fst.comp sch)
    (Primrec.fst.comp rest) (Primrec.fst.comp tail) (Primrec.snd.comp tail)
  exact Primrec₂.mk h

theorem primrec_stage (r : Nat) : Primrec (fun t => data (stage r t)) := by
  refine (Primrec.nat_rec₁ (data (Stage.seed r)) (primrec_advance r)).of_eq ?_
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance r t (Nat.rec (motive := fun _ => Data) (data (Stage.seed r)) (advance r) t) = _
    rw [ih,stage_succ]
    exact execute_data (Source.schedule t)

theorem primrec_edgeBy (r : Nat) {k p i j t : α → Nat}
    (hk : Primrec k) (hp : Primrec p) (hi : Primrec i) (hj : Primrec j) (ht : Primrec t) :
    Primrec (fun z => edgeBy r (k z) (p z) (i z) (j z) (t z)) := by
  have h := primrec_enabled (Primrec.const r) ((primrec_stage r).comp ht) hk hp hi hj
  refine h.decide.of_eq ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [edgeBy,decide_eq_true_eq]
  exact enabled_data ⟨k z,p z,i z,j z⟩

theorem primrec_before {r : Nat} (hr : 0 < r) : Primrec₂ (before r) := by
  have m : Primrec (fun z : Nat × Nat => max z.1 z.2) := Primrec.nat_max
  have d := (primrec_stage r).comp (Source.Code.primrec_publicTime.comp m)
  have test := Primrec.nat_lt.comp (primrec_pos.comp d Primrec.fst)
    (primrec_pos.comp d Primrec.snd)
  apply Primrec₂.mk
  refine test.decide.of_eq ?_
  rintro ⟨i,j⟩
  have h := born hr (max i j)
  have hi := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h
  have hj := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,before_iff hr,pos_data hi,pos_data hj]
  exact ⟨fun l => ⟨_,hi,hj,l⟩,
    fun l => (lt_at (x := point hr i) (y := point hr j)
      (t := Source.Code.publicTime (max i j)) hi hj l).2.2⟩

theorem primrec_lt {r : Nat} (hr : 0 < r) : PrimrecRel (lt r) := by
  unfold lt
  exact (Primrec.eq.comp (primrec_before hr) (Primrec.const true))

end OneY.PairPTO.Sparse.Code
