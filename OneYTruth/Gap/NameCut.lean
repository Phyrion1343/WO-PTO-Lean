import OneYTruth.Gap.NamePower

/-!
# The top ordinal of a packet dominates its address

To rule out a shorter cut, take the least address whose rank is
below its represented ordinal. Decoding that rank as an earlier
address gives a smaller counterexample. The least-element principle
used here applies only to bounded source formulas.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)


theorem digits (q : Query S C) (old : ∀ x, Mem P (M.idx (setLast H (beginIndex H k) x))
      M.head.height) : Nonempty (Digits C M.head.height) := by
  refine ⟨⟨_,old,fun l => (M.idx_mem _ _).mpr (set_lt H l),?_⟩⟩
  intro W Γ i t
  apply M.ord_query q
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases h : j = Fin.last k
  · simp only [setLast,ofLex_toLex,if_pos h]
    exact t
  simp only [setLast,ofLex_toLex,if_neg h]
  exact Term.const _

noncomputable def nat (n : Num V) : Num P :=
  ⟨M.idx (low H k n),(M.head.numbers _).mpr (by
    rw [← M.omega,M.idx_mem]
    exact (low_iff H _).mpr ⟨_,rfl⟩)⟩

theorem nat_lt {i j : Num V} (l : cast H i < cast H j) :
    Mem P (M.nat i).val (M.nat j).val := (M.idx_mem _ _).mpr (set_lt H l)

theorem nat_query (q : Query S C) {i : Z → Num V} (h : Term Δ (fun x => (i x).val)) :
    C.Computed Δ (fun z => (M.nat (i z)).val) := by
  apply M.ord_query q
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases e : j = Fin.last k
  · simp only [low,setLast,ofLex_toLex,if_pos e]
    exact h
  simp only [low,setLast,ofLex_toLex,if_neg e]
  exact Term.const _

theorem dominates (q : Query S C) {i : Index H k} {c : S.Obj} (o : Head.Ord P c)
    (R : Index H k → S.Obj → Prop)
    (total : ∀ j, j ≤ i → ∃ z, Mem P z c ∧ R j z)
    (lt : ∀ {j l z w}, j < l → R j z → R l w → Mem P z w)
    (query : ∀ {Z : Type} {Δ : Set (Z → U)} (j : Z → Index H k) (z : Z → S.Obj),
      Input H Δ j → C.Computed Δ z → Def V Δ (fun x => R (j x) (z x))) :
    Mem P (M.idx i) c := by
  obtain ⟨j,rfl⟩ := (M.ordinal_iff _).mp o
  rw [M.idx_mem]
  by_contra! l
  let bad := fun t => ∃ z, Mem P z (M.idx j) ∧ R t z ∧ Mem P z (M.idx t)
  have d : Readable H k bad := by
    intro Y Γ t a b
    have h : Input H Γ t := ⟨a,b⟩
    let r := Coding.Computed.new C Γ
    exact Coding.Computed.ex (C := C) (P := fun y z =>
      Mem P z (M.idx j) ∧ R (t y) z ∧ Mem P z (M.idx (t y)))
      ((r.mem (.const C _)).and ((query _ _ (h.fst _) r).and
        (r.mem ((M.ord_query q h).fst _))))
  obtain ⟨v,m,r⟩ := total j l
  obtain ⟨t,⟨z,h,f,p⟩,e⟩ := least_address d ⟨j,v,m,r,m⟩
  obtain ⟨u,b,rfl⟩ := (M.below _ _).mp p
  obtain ⟨w,n,g⟩ := total u (((M.idx_mem _ _).mp h).le.trans l)
  exact e u b ⟨w,n,g,lt b g f⟩

theorem cutoff (q : Query S C) (D : Digits C M.head.height)
    (i : Index H k) {b c : S.Obj}
    (cut : Check.Cut P (k+1) (M.nat (ofLex i).1).val M.head.height b c) :
    Mem P (M.idx i) c := by
  letI := numOrder H
  obtain ⟨pow,x,y,m,l,⟨u,_,four⟩,⟨v,_,forty⟩,times,sum,op⟩ := cut
  have bound := PacketTower.prod_right M.head times ((four u).mpr (.inr rfl))
  have top := PacketTower.sum_pos M.head sum ((forty v).mpr (.inr rfl))
  have mon := bound.down M.head sum.1 times.2.1.1 op.2.1 top
  obtain ⟨F⟩ := D.words pow
  obtain ⟨B⟩ := PacketTower.chart op
  let R := fun (j : Index H k) (z : S.Obj) => ∃ w, F.rank (ofLex (ofLex j).2) w ∧
    Thin.Index.Row P B.graph (M.nat (ofLex j).1).val w z
  refine M.dominates q B.ord R ?_ ?_ ?_
  · intro j h
    have inn : Mem P (M.nat (ofLex j).1).val l := by
      rcases h.lt_or_eq with a|a
      · rcases Prod.Lex.lt_iff.mp a with f|⟨e,_⟩
        · exact op.2.1.1 _ mon _ (M.nat_lt f)
        rw [show (ofLex j).1 = (ofLex i).1 from e]
        exact mon
      exact a.symm ▸ mon
    obtain ⟨w,mw,p⟩ := F.full (ofLex (ofLex j).2)
    obtain ⟨z,t⟩ := B.total _ _ ⟨inn,mw⟩
    exact ⟨z,(B.clean.typed t).2,w,p,t⟩
  · rintro j t z w a ⟨_,u,p⟩ ⟨_,v,r⟩
    apply (B.cmp _ _ _ p _ _ _ r).2.mpr
    rcases Prod.Lex.lt_iff.mp a with f|⟨e,g⟩
    · exact .inl (M.nat_lt f)
    exact .inr ⟨congrArg (fun n => (M.nat n).val) e,F.strict g u v⟩
  · intro Z Δ j z e t
    let r := Coding.Computed.new C Δ
    exact Coding.Computed.ex (C := C) (P := fun x w =>
        F.rank (ofLex (ofLex (j x)).2) w ∧
          Thin.Index.Row P B.graph (M.nat (ofLex (j x)).1).val w (z x))
      ((F.query _ _ (fun h => (e.rest h).fst _) r).and
        (Coding.Computed.row _ ((M.nat_query q e.first).fst _) r (t.fst _)))

#print axioms digits
#print axioms cutoff
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
