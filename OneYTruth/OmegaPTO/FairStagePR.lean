import OneYTruth.OmegaPTO.FairProgram

namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO
open scoped Classical

theorem pr_width (K r : Nat) : Primrec (fun t => (atTime K r t).n) :=
  Primrec.fst.comp (pr_stage K r)

theorem pr_facts (K r : Nat) {A : Type} [Primcodable A] {t i : A → Nat}
    {q : A → Key K Nat} {x y : A → Nat}
    (ht : Primrec t) (hi : Primrec i) (hq : Primrec q) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => (atTime K r (t a)).A (i a) (q a) (x a) (y a)) :=
  (pr_lookup ((pr_stage K r).comp ht) hi hq hx hy).of_eq (by intro a; rw [read_eq])

theorem pr_stored (K r : Nat) : Primrec₂ (fun t => pos (data (atTime K r t))) :=
  Primrec₂.mk (pr_pos.comp ((pr_stage K r).comp Primrec.fst) Primrec.snd)

theorem pr_cut (K r : Nat) : Primrec (fun m => (event K r m).c) := by
  have a := Source.Code.primrec_schedule
  have i := Primrec.fst.comp a
  have v := (primrec_unpack K).comp (Primrec.fst.comp (Primrec.snd.comp a))
  have x := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have y := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have p := pr_held K r Primrec.id i v x y
  refine (Primrec.ite p ((pr_stored K r).comp Primrec.id x)
    ((pr_stored K r).comp Primrec.id (Primrec.const 0))).of_eq ?_
  intro m
  let z := Source.schedule m
  change (if (atTime K r m).Held z.k (unpack K z.p) z.c z.u then
    pos (data (atTime K r m)) z.c else pos (data (atTime K r m)) 0) = _
  unfold event choose
  split
  · next h => exact pos_data h.1
  · exact pos_data (run K r m).pulse.1

theorem pr_physical (K r : Nat) : Primrec₂ (fun t => (atTime K r t).pos) := by
  have u := (pr_cut K r).comp (show Primrec (fun z : Nat × Nat => z.1-1)
    from Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  have v := (pr_width K r).comp (show Primrec (fun z : Nat × Nat => z.1-1)
    from Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
  apply Primrec₂.mk
  refine (Primrec.ite (Primrec.nat_lt.comp Primrec.snd ((pr_width K r).comp Primrec.fst))
    ((pr_stored K r).comp Primrec.fst Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.snd
      (Primrec.nat_add.comp u (Primrec.nat_sub.comp Primrec.snd v)))).of_eq ?_
  rintro ⟨m,x⟩
  by_cases l : x < (atTime K r m).n
  · exact (if_pos l).trans (pos_data l)
  rw [if_neg l]
  cases m with
  | zero => rfl
  | succ m =>
    have t : ¬ x < (atTime K r m).n := fun e => l (e.trans (event _ _ _).grows)
    exact (if_neg (Nat.succ_ne_zero m)).trans (if_neg t).symm

end OmegaY.PTO.Fair.Code
#print axioms OmegaY.PTO.Fair.Code.pr_physical