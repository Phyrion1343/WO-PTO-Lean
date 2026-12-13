import TBMS.PTO.FairProgram

namespace TBMS.PTO.Fair.Code
open OneY.PairPTO
open scoped Classical

variable {L : Nat → Nat → Prop} (hL : PrimrecRel L)
include hL

theorem pr_width : Primrec (fun t => (atTime L t).n) :=
  Primrec.fst.comp (pr_stage hL)

theorem pr_facts {A : Type} [Primcodable A] {t i : A → Nat}
    {x y : A → Nat}
    (ht : Primrec t) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => (atTime L (t a)).A (i a) (x a) (y a)) :=
  (pr_lookup ((pr_stage hL).comp ht) hi hx hy).of_eq (by intro a; rw [read_eq])

theorem pr_stored : Primrec₂ (fun t => pos (data (atTime L t))) :=
  Primrec₂.mk (pr_pos.comp ((pr_stage hL).comp Primrec.fst) Primrec.snd)

theorem pr_cut : Primrec (fun m => (event L m).c) := by
  have a := Source.Code.primrec_schedule
  have i := Primrec.fst.comp a

  have x := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have y := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have p := pr_held hL Primrec.id i x y
  refine (Primrec.ite p ((pr_stored hL).comp Primrec.id x)
    ((pr_stored hL).comp Primrec.id (Primrec.const 0))).of_eq ?_
  intro m
  let z := Source.schedule m
  change (if (atTime L m).Held z.k z.c z.u then
    pos (data (atTime L m)) z.c else pos (data (atTime L m)) 0) = _
  unfold event choose
  split
  · next h => exact pos_data h.1
  · exact pos_data (run L m).pulse.1

theorem pr_target : Primrec (fun m => (event L m).u) := by
  have a := Source.Code.primrec_schedule
  have i := Primrec.fst.comp a

  have x := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have y := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have p := pr_held hL Primrec.id i x y
  refine (Primrec.ite p ((pr_stored hL).comp Primrec.id y)
    ((pr_stored hL).comp Primrec.id (Primrec.const 1))).of_eq ?_
  intro m
  let z := Source.schedule m
  change (if (atTime L m).Held z.k z.c z.u then
    pos (data (atTime L m)) z.u else pos (data (atTime L m)) 1) = _
  unfold event choose
  split
  · next h => exact pos_data h.2.1
  · exact pos_data (run L m).pulse.2.1

theorem pr_level : Primrec (fun m => (event L m).q) := by
  have a := Source.Code.primrec_schedule
  have i := Primrec.fst.comp a

  have x := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have y := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have p := pr_held hL Primrec.id i x y
  refine (Primrec.ite p i (Primrec.const 0)).of_eq ?_
  intro m
  let z := Source.schedule m
  change (if (atTime L m).Held z.k z.c z.u then z.k else 0) = _
  unfold event choose
  split <;> rfl

theorem pr_shift : Primrec₂ (fun m => old (event L m).c (event L m).u) :=
  Primrec₂.mk (pr_old ((pr_cut hL).comp Primrec.fst) ((pr_target hL).comp Primrec.fst)
    Primrec.snd)

theorem pr_physical : Primrec₂ (fun t => (atTime L t).pos) := by
  have u := (pr_cut hL).comp (show Primrec (fun z : Nat × Nat => z.1-1)
    from Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  have v := (pr_width hL).comp (show Primrec (fun z : Nat × Nat => z.1-1)
    from Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  apply Primrec₂.mk
  refine (Primrec.ite (Primrec.nat_lt.comp Primrec.snd ((pr_width hL).comp Primrec.fst))
    ((pr_stored hL).comp Primrec.fst Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.snd
      (Primrec.nat_add.comp u (Primrec.nat_sub.comp Primrec.snd v)))).of_eq ?_
  rintro ⟨m,x⟩
  by_cases l : x < (atTime L m).n
  · exact (if_pos l).trans (pos_data l)
  rw [if_neg l]
  cases m with
  | zero => rfl
  | succ m =>
    have t : ¬ x < (atTime L m).n := fun e => l (e.trans (event _ _).grows)
    exact (if_neg (Nat.succ_ne_zero m)).trans (if_neg t).symm

end TBMS.PTO.Fair.Code
#print axioms TBMS.PTO.Fair.Code.pr_physical
