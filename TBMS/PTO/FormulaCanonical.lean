import TBMS.PTO.FairStagePR
import TBMS.PTO.FormulaPlan
import TBMS.PTO.FormulaRaw

/-! The static fair run as a numerical plan. The reverse map is a
finite table. Closure rules are recovered on the old coordinates. -/
namespace TBMS.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo
open Fair

noncomputable def schedule (Q : Nat → Nat → Prop) : Plan Nat where
  width t := (atTime Q t).n
  pos t := (atTime Q t).pos
  edge t i _ x y := (atTime Q t).A i x y

theorem effective {Q : Nat → Nat → Prop} (h : PrimrecRel Q) : (schedule Q).Effective := by
  refine ⟨Code.pr_width h,Code.pr_physical h,?_⟩
  exact Code.pr_facts h Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

theorem scheduled_step (Q : Nat → Nat → Prop) (t : Nat) :
    ∃ c u θ d, Fire (schedule Q) Nat.succ entry Q t c u θ d := by
  let s := atTime Q t
  let m := event Q t
  let c := m.c
  let u := m.u
  let n := s.n
  have cu : c < u := m.cu
  have un : u < n := m.un
  let N := n + (u - c)
  let down := fun i => if i < c then i else i - (u - c)
  obtain ⟨d,hd⟩ := entry_surj N (fun i => down i.val)
  have get (i) (l : i < N) : entry d i = down i := hd ⟨i,l⟩
  have rev (i) (l : i < n) : Plan.Fixed c u (old c u i) ∧ entry d (old c u i) = i := by
    have b : old c u i < N := by unfold old OneY.PairPTO.Price.old N; split <;> omega
    rw [get _ b]
    unfold Plan.Fixed down old OneY.PairPTO.Price.old
    split_ifs <;> omega
  refine ⟨c,u,m.q,d,cu,un,m.ok.2.2,?_,?_,?_,?_,?_⟩
  · intro i ic
    rw [get _ (show i < N by unfold N; omega)]
    exact if_pos ic
  · intro i iu im
    change i < N at im
    change ¬entry d i < c ∧ entry d i < n
    rw [get _ im]
    unfold N at im
    unfold down
    split <;> omega
  · intro i j iu ij jm
    change j < N at jm
    rw [get _ (ij.trans jm),get _ jm]
    unfold down
    split_ifs <;> omega
  · intro i hin
    change Plan.Fixed c u (m.result.pos i) ∧ entry d (m.result.pos i) = s.pos i
    rw [m.position hin]
    exact rev _ (s.slot hin)
  · intro i p x y e
    change Fair.Fire Q s.A n (s.pos 0) (s.pos 1) m.q c u i x y at e
    cases e with
    | @keep i x y a =>
      obtain ⟨_,l,b⟩ := s.good.valid a
      refine .inr (.inr ⟨(rev x (l.trans b)).1,(rev y b).1,?_⟩)
      rw [(rev x (l.trans b)).2,(rev y b).2]
      exact .inl ⟨_,.inl rfl,a⟩
    | copy a b => exact .inl ⟨b,a⟩
    | endpoint a h =>
      have du := (rev c (cu.trans un)).2
      rw [old_cut cu] at du
      exact .inr (.inl ⟨old_cut cu,(s.good.valid a).2.1,du,a,h⟩)
    | @weak i j x y a _ h =>
      obtain ⟨_,l,b⟩ := s.good.valid a
      refine .inr (.inr ⟨(rev x (l.trans b)).1,(rev y b).1,?_⟩)
      rw [(rev x (l.trans b)).2,(rev y b).2]
      exact .inl ⟨j,.inr h,a⟩
    | @trans i x y z a b =>
      have xl := (s.good.valid a).2.1.trans (s.good.valid a).2.2
      have zl := (s.good.valid b).2.2
      refine .inr (.inr ⟨(rev x xl).1,(rev z zl).1,?_⟩)
      rw [(rev x xl).2,(rev z zl).2]
      exact .inr (.inl ⟨y,a,b⟩)
    | publicEdge _ =>
      obtain ⟨_,l,b⟩ := s.good.valid s.pulse
      exact .inr (.inr ⟨(rev _ (l.trans b)).1,(rev _ b).1,
        .inr (.inr ⟨(rev _ (l.trans b)).2,(rev _ b).2⟩)⟩)

theorem schedule_valid (Q : Nat → Nat → Prop) :
    Valid (schedule Q) Nat.succ entry Q (Fair.Lt Q) := by
  refine ⟨rfl,rfl,rfl,?_,fun i => ⟨i,born Q i⟩,?_,?_,?_,scheduled_step Q⟩
  · exact fun t _ _ _ _ edge => (atTime Q t).good.valid edge
  · exact fun _ _ h => not_lt.mpr ((width (L:=Q)).monotone (not_lt.mp h))
  · exact fun t _ h => (atTime Q t).slot h
  · exact fun t _ _ a b => (at_iff (L:=Q) (m:=t) a b).mp

end TBMS.PTO.Sentence.Local
#print axioms TBMS.PTO.Sentence.Local.schedule_valid
#print axioms TBMS.PTO.Sentence.Local.effective
