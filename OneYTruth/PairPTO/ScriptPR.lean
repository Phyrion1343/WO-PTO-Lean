import OneYTruth.PairPTO.ScriptBox
import OneYTruth.PairPTO.ScriptCopy

/-! Primitive recursion for the finite interpreter, uniform in the layer count. -/
namespace OneY.PairPTO.Scripts

open Sparse.Code (primrec_tab)

variable {α : Type} [Primcodable α]

theorem primrec_read {A : α → Box} {i x y : α → Nat}
    (hA : Primrec A) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => (read (A z)).2 (i z) (x z) (y z)) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
    ((Primrec.list_getD []).comp (Primrec.snd.comp hA) hi) hx) hy

theorem primrec_pack {s n : α → Nat} {D : α → Scores}
    (hs : Primrec s) (hn : Primrec n)
    (hD : Primrec (fun z : ((α × Nat) × Nat) × Nat =>
      D z.1.1.1 z.1.1.2 z.1.2 z.2)) :
    Primrec fun z => pack (s z) (n z,D z) := by
  unfold pack
  refine hn.pair ?_
  apply primrec_tab hs
  apply Primrec₂.mk
  apply primrec_tab (hn.comp Primrec.fst)
  apply Primrec₂.mk
  apply primrec_tab (hn.comp (Primrec.fst.comp Primrec.fst))
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    hD (Primrec.const 0)

theorem primrec_legal {s : α → Nat} {A : α → Box} {q : α → Cmd}
    (hs : Primrec s) (hq : Primrec q) (hA : Primrec A) :
    PrimrecPred fun z => legal (s z) (q z) (read (A z)) := by
  have c := Primrec.fst.comp hq
  have u := Primrec.fst.comp (Primrec.snd.comp hq)
  have t := Primrec.snd.comp (Primrec.snd.comp hq)
  have k := Primrec.fst.comp t
  have j := Primrec.snd.comp t
  exact (Primrec.nat_lt.comp c u).and ((Primrec.nat_lt.comp u (Primrec.fst.comp hA)).and
    ((Primrec.nat_lt.comp k hs).and
      (Primrec.nat_le.comp (Primrec.succ.comp j) (primrec_read hA k c u))))

theorem primrec_advance {s : α → Nat} {A : α → Box} {q : α → Cmd}
    (hs : Primrec s) (hq : Primrec q) (hA : Primrec A) :
    Primrec fun z => pack (s z) (advance (q z) (read (A z))) := by
  have c := Primrec.fst.comp hq
  have u := Primrec.fst.comp (Primrec.snd.comp hq)
  have t := Primrec.snd.comp (Primrec.snd.comp hq)
  have k := Primrec.fst.comp t
  have j := Primrec.snd.comp t
  refine primrec_pack (n := fun z => (A z).1 + ((q z).2.1 - (q z).1))
    (D := fun z => Scores.copy (read (A z)).2 (q z).1 (q z).2.1 (q z).2.2.1 (q z).2.2.2)
    hs (Primrec.nat_add.comp (Primrec.fst.comp hA) (Primrec.nat_sub.comp u c)) ?_
  have project : Primrec (fun z : ((α × Nat) × Nat) × Nat => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have layer : Primrec (fun z : ((α × Nat) × Nat) × Nat => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact primrec_copy (α := ((α × Nat) × Nat) × Nat)
    (D := fun z => (read (A z.1.1.1)).2 z.1.1.2)
    (fun x y => primrec_read (hA.comp project) layer x y)
    (c.comp project) (u.comp project) (k.comp project) (j.comp project) layer
    (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem primrec_fireB {s : α → Nat} {A : α → Option Box} {q : α → Cmd}
    (hs : Primrec s) (hq : Primrec q) (hA : Primrec A) :
    Primrec fun z => fireB (s z) (q z) (A z) := by
  unfold fireB
  apply Primrec.option_bind hA
  apply Primrec₂.mk
  exact Primrec.ite (primrec_legal (hs.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd)
    (Primrec.option_some.comp
      (primrec_advance (hs.comp Primrec.fst) (hq.comp Primrec.fst) Primrec.snd))
    (Primrec.const none)

theorem primrec_runB {s : α → Nat} {A : α → Option Box} {p : α → List Cmd}
    (hs : Primrec s) (hp : Primrec p) (hA : Primrec A) :
    Primrec fun z => runB (s z) (p z) (A z) :=
  Primrec.list_foldr (h := fun z w => fireB (s z) w.1 w.2) hp hA
    (Primrec₂.mk (primrec_fireB (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))

theorem primrec_shrink {s m : α → Nat} {A : α → Box}
    (hs : Primrec s) (hm : Primrec m) (hA : Primrec A) :
    Primrec fun z => pack (s z) (m z,(read (A z)).2) :=
  primrec_pack (D := fun z => (read (A z)).2) hs hm
    (primrec_read (hA.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd)

theorem primrec_cutB {s m : α → Nat} {A : α → Option Box}
    (hs : Primrec s) (hm : Primrec m) (hA : Primrec A) :
    Primrec fun z => cutB (s z) (m z) (A z) := by
  unfold cutB
  apply Primrec.option_bind hA
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.nat_lt.comp (hm.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.option_some.comp
      (primrec_shrink (hs.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd))
    (Primrec.const none)

theorem primrec_finishB {s a : α → Nat} {A : α → Option Box}
    (hs : Primrec s) (ha : Primrec a) (hA : Primrec A) :
    Primrec fun z => finishB (s z) (a z) (A z) := by
  unfold finishB
  apply Primrec.option_bind ((@Primrec.decode Program _).comp ha)
  apply Primrec₂.mk
  exact primrec_cutB (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    (primrec_runB (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (hA.comp Primrec.fst))

theorem primrec_evalB {s : α → Nat} {p : α → List Nat} {A : α → Option Box}
    (hs : Primrec s) (hp : Primrec p) (hA : Primrec A) :
    Primrec fun z => evalB (s z) (p z) (A z) :=
  Primrec.list_foldl (h := fun z w => finishB (s z) w.2 w.1) hp hA
    (Primrec₂.mk (primrec_finishB (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)))

end OneY.PairPTO.Scripts
