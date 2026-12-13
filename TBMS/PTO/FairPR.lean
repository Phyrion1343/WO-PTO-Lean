import TBMS.PTO.FairData

namespace TBMS.PTO.Fair.Code
open OneY.PairPTO
open scoped Classical
variable {L : Nat → Nat → Prop} {A : Type} [Primcodable A]

theorem pr_all : Primrec all := by
  unfold all
  apply Primrec.list_flatMap Primrec.list_range
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
  apply Primrec₂.mk
  exact (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)

theorem pr_pos : Primrec₂ pos :=
  (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

theorem pr_old {c u x : A → Nat} (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => old (c z) (u z) (x z) :=
  Primrec.ite (Primrec.nat_lt.comp hx hc) hx (Primrec.nat_add.comp hx (Primrec.nat_sub.comp hu hc))

theorem pr_exists {S : A → List Atom} {P : Atom → A → Prop}
    (h : Primrec S) (p : PrimrecPred (fun z : Atom × A => P z.1 z.2)) :
    PrimrecPred fun z => ∃ a ∈ S z, P a z :=
  (PrimrecRel.exists_mem_list (R:=P) p).comp h Primrec.id

theorem pr_lookup {D : A → Data} {i x y : A → Nat}
    (h : Primrec D) (j : Primrec i) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => lookup (D z) (i z) (x z) (y z) := by
  have p : PrimrecPred (fun z : Atom × A => z.1 = (i z.2,x z.2,y z.2)) :=
    Primrec.eq.comp Primrec.fst ((j.pair (a.pair b)).comp Primrec.snd)
  apply (pr_exists (P:=fun v z => v=(i z,x z,y z)) (Primrec.snd.comp (Primrec.snd.comp h)) p).of_eq
  intro z
  simp [lookup]

theorem pr_enabled {D : A → Data} {i x y : A → Nat}
    (h : Primrec D) (j : Primrec i) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => enabled (D z) (i z) (x z) (y z) := by
  have n := Primrec.fst.comp h
  exact (Primrec.nat_lt.comp a n).and ((Primrec.nat_lt.comp b n).and
    (pr_lookup h j (pr_pos.comp h a) (pr_pos.comp h b)))

theorem pr_store {n : A → Nat} {f : A → Nat → Nat} {M : A → Facts}
    (hn : Primrec n) (hf : Primrec₂ f)
    (p : PrimrecPred (fun x : Atom × A => trueAt (M x.2) x.1)) :
    Primrec fun z => store (n z) (f z) (M z) := by
  have q : PrimrecRel (fun a z => trueAt (M z) a) := p
  exact hn.pair ((Sparse.Code.primrec_tab hn hf).pair
    (q.listFilter.comp (pr_all.comp hn) Primrec.id))

theorem pr_insert {D : A → Data} {c u x : A → Nat}
    (h : Primrec D) (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => insert (D z) (c z) (u z) (x z) :=
  Primrec.ite (Primrec.nat_lt.comp hx (Primrec.fst.comp h))
    (pr_old hc hu (pr_pos.comp h hx))
    (Primrec.nat_add.comp hc (Primrec.nat_sub.comp hx (Primrec.fst.comp h)))

variable (hL : PrimrecRel L)
include hL

theorem pr_update {D : A → Data} {q c u i x y : A → Nat}
    (h : Primrec D) (hq : Primrec q) (hc : Primrec c) (hu : Primrec u)
    (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => update L (D z) (q z) (c z) (u z) (i z) (x z) (y z) := by
  have small := Primrec.nat_lt.comp hi (Primrec.succ.comp (Primrec.fst.comp h))
  have keys := Primrec.snd.comp (Primrec.snd.comp h)
  apply PrimrecPred.or
  · apply pr_exists keys
    have a : Primrec (fun z : Atom × A => z.1) := Primrec.fst
    have j := Primrec.fst.comp a
    have v := Primrec.fst.comp (Primrec.snd.comp a)
    have w := Primrec.snd.comp (Primrec.snd.comp a)
    have x' := hx.comp (show Primrec (fun z : Atom × A => z.2) from Primrec.snd)
    have y' := hy.comp (show Primrec (fun z : Atom × A => z.2) from Primrec.snd)
    have i' := hi.comp (show Primrec (fun z : Atom × A => z.2) from Primrec.snd)
    have same := Primrec.eq.comp i' j
    have first := Primrec.eq.comp x' (pr_old (hc.comp Primrec.snd) (hu.comp Primrec.snd) v)
    have second := Primrec.eq.comp y' (pr_old (hc.comp Primrec.snd) (hu.comp Primrec.snd) w)
    apply (first.and (second.and (same.or ((small.comp Primrec.snd).and (hL.comp i' j))))).or
    apply (same.and ((Primrec.eq.comp x' v).and ((Primrec.eq.comp y' w).and
       (Primrec.nat_lt.comp y' (hu.comp Primrec.snd))))).or
    apply (same.and ((Primrec.eq.comp x' v).and
      (((Primrec.eq.comp hy (pr_old hc hu hc)).comp Primrec.snd).and
      ((Primrec.eq.comp w (hu.comp Primrec.snd)).and ((hL.comp hi hq).comp Primrec.snd))))).or
    apply pr_exists (keys.comp Primrec.snd)
    have b : Primrec (fun z : Atom × Atom × A => z.1) := Primrec.fst
    have z := Primrec.fst.comp (Primrec.snd.comp b)
    have t := Primrec.snd.comp (Primrec.snd.comp b)
    have target := pr_old (hc.comp (Primrec.snd.comp Primrec.snd))
      (hu.comp (Primrec.snd.comp Primrec.snd)) t
    exact (same.comp Primrec.snd).and ((Primrec.eq.comp (i'.comp Primrec.snd)
      (Primrec.fst.comp b)).and ((Primrec.eq.comp (w.comp Primrec.snd) z).and
      ((first.comp Primrec.snd).and (Primrec.eq.comp (y'.comp Primrec.snd) target))))
  · exact small.and ((Primrec.eq.comp hx (pr_old hc hu (pr_pos.comp h (Primrec.const 0)))).and
      (Primrec.eq.comp hy (pr_old hc hu (pr_pos.comp h (Primrec.const 1)))))

theorem pr_apply {q x y : A → Nat} {D : A → Data}
    (h : Primrec D) (j : Primrec q) (a : Primrec x) (b : Primrec y) :
    Primrec fun z => applyMove L (D z) (q z) (x z) (y z) := by
  have c := pr_pos.comp h a
  have u := pr_pos.comp h b
  unfold applyMove
  apply pr_store (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.nat_sub.comp u c))
    (Primrec₂.mk (pr_insert (h.comp Primrec.fst) (c.comp Primrec.fst) (u.comp Primrec.fst)
      Primrec.snd))
  have w : Primrec (fun z : Atom × A => z.1) := Primrec.fst
  have m := Primrec.snd.comp w
  exact pr_update hL (h.comp Primrec.snd) (j.comp Primrec.snd)
    (c.comp Primrec.snd) (u.comp Primrec.snd) (Primrec.fst.comp w)
    (Primrec.fst.comp m) (Primrec.snd.comp m)

end TBMS.PTO.Fair.Code
#print axioms TBMS.PTO.Fair.Code.pr_apply
