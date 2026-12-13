import OneYTruth.OmegaPTO.FairData
import OneYTruth.OmegaPTO.FairPRKeys

namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO
open scoped Classical

variable {K : Nat} {A : Type} [Primcodable A]

theorem pr_all (K : Nat) : Primrec₂ (all K) := by
  unfold all
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap ((pr_indices _).comp (Primrec.snd.comp Primrec.fst))
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  apply Primrec₂.mk
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  apply Primrec₂.mk
  exact (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem pr_pos : Primrec₂ pos :=
  (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

theorem pr_old {c u x : A → Nat} (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => old (c z) (u z) (x z) :=
  Primrec.ite (Primrec.nat_lt.comp hx hc) hx (Primrec.nat_add.comp hx (Primrec.nat_sub.comp hu hc))

theorem pr_exists {L : A → List Atom} {P : Atom → A → Prop}
    (h : Primrec L) (p : PrimrecPred (fun z : Atom × A => P z.1 z.2)) :
    PrimrecPred fun z => ∃ a ∈ L z, P a z :=
  (PrimrecRel.exists_mem_list (R:=P) p).comp h Primrec.id

theorem pr_lookup {D : A → Data} {i x y : A → Nat} {q : A → Key K Nat}
    (h : Primrec D) (j : Primrec i) (t : Primrec q) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => lookup K (D z) (i z) (q z) (x z) (y z) := by
  apply pr_exists (Primrec.snd.comp (Primrec.snd.comp h))
  have e : Primrec (fun z : Atom × A => z.1) := Primrec.fst
  have r := Primrec.snd.comp e
  have s := Primrec.snd.comp r
  exact (Primrec.eq.comp (Primrec.fst.comp e) (j.comp Primrec.snd)).and
    ((Primrec.eq.comp ((primrec_unpack K).comp (Primrec.fst.comp r)) (t.comp Primrec.snd)).and
      ((Primrec.eq.comp (Primrec.fst.comp s) (a.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.snd.comp s) (b.comp Primrec.snd))))

theorem pr_enabled {D : A → Data} {i x y : A → Nat} {q : A → Key K Nat}
    (h : Primrec D) (j : Primrec i) (t : Primrec q) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => enabled K (D z) (i z) (q z) (x z) (y z) := by
  have n := Primrec.fst.comp h
  exact (Primrec.nat_lt.comp a n).and ((Primrec.nat_lt.comp b n).and
    (((primrec_support _).comp t n).and
      (pr_lookup h j (primrec_map (Primrec₂.mk (pr_pos.comp (h.comp Primrec.fst) Primrec.snd)) t)
        (pr_pos.comp h a) (pr_pos.comp h b))))

theorem pr_emits {i c u j x y : A → Nat} {q v : A → Key K Nat} {w : A → Atom}
    (hi : Primrec i) (hq : Primrec q) (hc : Primrec c) (hu : Primrec u)
    (hw : Primrec w) (hj : Primrec j) (hv : Primrec v) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => emits (i z) (q z) (c z) (u z) (w z) (j z) (v z) (x z) (y z) := by
  have t := (primrec_unpack K).comp (Primrec.fst.comp (Primrec.snd.comp hw))
  have pair := Primrec.snd.comp (Primrec.snd.comp hw)
  have a := Primrec.fst.comp pair
  have b := Primrec.snd.comp pair
  have early := (Primrec.nat_lt.comp hj hi).or
    ((Primrec.eq.comp hj hi).and ((primrec_lt _).comp t hq))
  have mv := primrec_map (f:=fun z => old (c z) (u z)) (Primrec₂.mk (pr_old (hc.comp Primrec.fst)
    (hu.comp Primrec.fst) Primrec.snd)) t
  have le := (primrec_le _).comp hv t
  have keep := (Primrec.eq.comp hx (pr_old hc hu a)).and
    ((Primrec.eq.comp hy (pr_old hc hu b)).and ((primrec_le _).comp hv mv))
  have copy := (Primrec.eq.comp hx a).and ((Primrec.eq.comp hy b).and
    ((Primrec.nat_lt.comp b hu).and le))
  have ret := (Primrec.eq.comp hx a).and ((Primrec.eq.comp hy (pr_old hc hu hc)).and
    ((Primrec.eq.comp b hu).and (early.and le)))
  exact (Primrec.eq.comp (Primrec.fst.comp hw) hj).and (keep.or (copy.or ret))

theorem pr_update {D : A → Data} {i c u j x y : A → Nat} {q v : A → Key K Nat}
    (h : Primrec D) (hi : Primrec i) (hq : Primrec q) (hc : Primrec c) (hu : Primrec u)
    (hj : Primrec j) (hv : Primrec v) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => update (D z) (i z) (q z) (c z) (u z) (j z) (v z) (x z) (y z) := by
  apply ((primrec_fits _).comp hv hx).and
  apply pr_exists (Primrec.snd.comp (Primrec.snd.comp h))
  exact pr_emits (hi.comp Primrec.snd) (hq.comp Primrec.snd) (hc.comp Primrec.snd)
    (hu.comp Primrec.snd) Primrec.fst (hj.comp Primrec.snd) (hv.comp Primrec.snd)
    (hx.comp Primrec.snd) (hy.comp Primrec.snd)

theorem pr_store {r n : A → Nat} {f : A → Nat → Nat} {M : A → Facts K}
    (hr : Primrec r) (hn : Primrec n) (hf : Primrec₂ f)
    (p : PrimrecPred (fun x : Atom × A => trueAt (M x.2) x.1)) :
    Primrec fun z => store (r z) (n z) (f z) (M z) := by
  have q : PrimrecRel (fun a z => trueAt (M z) a) := p
  exact hn.pair ((Sparse.Code.primrec_tab hn hf).pair
    (q.listFilter.comp ((pr_all K).comp hr hn) Primrec.id))

theorem pr_insert {D : A → Data} {c u x : A → Nat}
    (h : Primrec D) (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => insert (D z) (c z) (u z) (x z) :=
  Primrec.ite (Primrec.nat_lt.comp hx (Primrec.fst.comp h))
    (pr_old hc hu (pr_pos.comp h hx))
    (Primrec.nat_add.comp hc (Primrec.nat_sub.comp hx (Primrec.fst.comp h)))

theorem pr_apply {r i x y : A → Nat} {q : A → Key K Nat} {D : A → Data}
    (hr : Primrec r) (h : Primrec D) (hi : Primrec i) (t : Primrec q) (a : Primrec x)
    (b : Primrec y) :
    Primrec fun z => applyMove (r z) (D z) (i z) (q z) (x z) (y z) := by
  have c := pr_pos.comp h a
  have u := pr_pos.comp h b
  have p := primrec_map (f:=fun z => pos (D z)) (Primrec₂.mk (pr_pos.comp (h.comp Primrec.fst) Primrec.snd)) t
  unfold applyMove
  apply pr_store hr (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.nat_sub.comp u c))
    (Primrec₂.mk (pr_insert (h.comp Primrec.fst) (c.comp Primrec.fst) (u.comp Primrec.fst)
      Primrec.snd))
  have w : Primrec (fun z : Atom × A => z.1) := Primrec.fst
  have m := Primrec.snd.comp w
  have l := Primrec.snd.comp m
  exact pr_update (h.comp Primrec.snd) (hi.comp Primrec.snd) (p.comp Primrec.snd)
    (c.comp Primrec.snd) (u.comp Primrec.snd) (Primrec.fst.comp w)
    ((primrec_unpack K).comp (Primrec.fst.comp m)) (Primrec.fst.comp l) (Primrec.snd.comp l)

end OmegaY.PTO.Fair.Code
#print axioms OmegaY.PTO.Fair.Code.pr_apply