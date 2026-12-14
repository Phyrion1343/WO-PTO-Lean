import OneYTruth.Gap.HistoryBudget
import OneYTruth.Gap.HeadStage

/-!
# Lower and limit bounds on the internal ordinal product

A rank strictly below the first coordinate in a lexicographic product
would imply a least such counterexample in the head. The predecessor at
that rank and second coordinate zero is a smaller counterexample.
No external ordinal induction or standardness of the integers is used.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function PairLex
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)
  {b x y n m : O H} {s t r g : Old V}

theorem zero_le (x : O H) : zero H ≤ x :=
  le_of_not_gt (fun h => empty H (obj H x) h)

theorem next_le {x y : O H} (h : x < y) : next H x ≤ y :=
  le_of_not_gt fun u => (lt_next_iff H y x).mp u |>.not_gt h

noncomputable def zNum : Num V :=
  ⟨(obj H (zero H)).val,(H.numbers _).mpr (zero_lt_omega H)⟩

theorem cast_zNum : cast H (zNum H) = zero H := obj_inj H rfl

include H in
theorem bump_exists (i : Num V) : ∃ j : Num V, Check.Succ V i.val j.val := by
  obtain ⟨j,m,h⟩ := H.least.1.2 _ ((H.numbers _).mp i.property)
  exact ⟨⟨j,(H.numbers _).mpr m⟩,h⟩

noncomputable def bump (i : Num V) : Num V := (bump_exists H i).choose

theorem bump_gt (i : Num V) : Mem V i.val (bump H i).val :=
  ((bump_exists H i).choose_spec i.val).mpr (.inr rfl)

theorem bump_cast (i : Num V) : cast H (bump H i) = next H (cast H i) := by
  apply obj_inj
  apply Image.ext H.model
  intro t
  rw [succ]
  exact ((bump_exists H i).choose_spec t.val).trans (or_congr Iff.rfl ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)

theorem bumps {n : O H} (h : n < omega H) : ∃ m, n < m ∧ m < omega H := by
  let i : Num V := ⟨(obj H n).val,(H.numbers _).mpr h⟩
  exact ⟨cast H (bump H i),bump_gt H i,num_lt_omega H (bump H i)⟩

def failure : Formula :=
  .ex 8 (.ex 9 (.ex 10 (.and (Graph.pair 0 8 9)
    (.and (Graph.entry 7 0 10) (bel 10 8)))))

theorem failure_matrix : Matrix false failure :=
  .exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (.both (Pure.entry_matrix _ _ _) (.mem _ _)))))

theorem failure_fresh : ¬failure.free false 2 := by
  have a := Pure.pair_slots 0 8 9 2
  have b := Pure.entry_slots 7 0 10 2
  simp only [failure,bel,free,forall_const]
  grind

theorem Strip.rank_ge (p : Strip H b x n s) (hb : zero H < b)
    (e : Edges (part V) s r) (z : Old V) (i j y : O H)
    (q : Graph.Pair (part V) z (obj H i) (obj H j))
    (v : SetRank.Value (part V) s r z (obj H y)) : i ≤ y := by
  have min := minima H.model (p.pairs H) e
  obtain ⟨g,k⟩ := SetRank.graph H.model min
  let σ : ℕ → Old V := update (fun _ => s) 7 g
  obtain ⟨bad,l⟩ := H.model.separate failure failure_matrix failure_fresh σ (fun _ _ => False)
  simp (disch := decide) only [failure,σ,Real,Graph.pair_real,Graph.entry_real,
    update_of_ne,update_self,bel,← show ∀ x y, Mem (part V) x y = part V 0 x y from
      fun _ _ => rfl,k] at l
  by_contra! h
  obtain ⟨u,mu,w⟩ := min bad (fun _ t => ((l _).mp t).1)
    ⟨z,(l _).mpr ⟨v.mem,_,_,_,q,v,h⟩⟩
  obtain ⟨a,f,t,j',o,c,d⟩ := (l _).mp mu
  obtain ⟨i',j'',e',_,u'⟩ := (p _).mp a
  obtain ⟨rfl,rfl⟩ := o.injective e'
  let v' := asOrd H j' (ordinal H.model (p.pairs H) e c)
  have vi : v' < i' := d
  have vx : v' < x := vi.trans_le (u'.elim le_of_lt (fun n => le_of_eq n.1))
  obtain ⟨a',t'⟩ := Image.pair H.model (obj H v') (obj H (zero H))
  have inside := (p _).mpr ⟨_,_,t',hb,.inl vx⟩
  have lt := (PairLex.lt t' e').mpr (.inl vi)
  obtain ⟨u'',u'''⟩ := SetRank.total H.model min inside
  have small := (predecessors H.model (p.pairs H) e c _).mpr ⟨a',lt,u'''⟩
  exact w _ ((l _).mpr ⟨inside,_,_,_,t',u''',small⟩) ((e _ _).mpr ⟨inside,a,lt⟩)

theorem pack_grows (hb : zero H < b) (hn : n < b) : x ≤ pack H b x n hn := by
  obtain ⟨s,p,r,e,u⟩ := (stripSize H b x n hn).choose_spec
  by_contra! h
  obtain ⟨z,q⟩ := Image.pair H.model (obj H (pack H b x n hn)) (obj H (zero H))
  have m := (p _).mpr ⟨_,_,q,hb,.inl h⟩
  obtain ⟨t,v⟩ := SetRank.total H.model (minima H.model (p.pairs H) e) m
  let y := asOrd H t (ordinal H.model (p.pairs H) e v)
  have k : y < pack H b x n hn := (u t).mpr ⟨z,v⟩
  exact (p.rank_ge H hb e z _ _ y q v).not_gt k

theorem split_grows (x : O H) (i : Num V) : x ≤ split H x i :=
  pack_grows H (zero_lt_omega H) _


/-- A nonempty whole block of type omega has no greatest element.
In a strip whose remainder is zero, applying this observation to the
last coordinate proves that its collapse is closed under successor. -/
theorem split_limit {x : O H} {y : O H} (h : y < split H x (zNum H)) :
    next H y < split H x (zNum H) := by
  obtain ⟨s,p,r,e,g⟩ := (stripSize H (omega H) x (cast H (zNum H))
    (num_lt_omega H _)).choose_spec
  obtain ⟨z,v⟩ := (g _).mp ((lt_iff H _ _).mp h)
  obtain ⟨i,j,q,b,u⟩ := (p _).mp v.mem
  have ix := u.resolve_right (fun a => (zero_le H j).not_gt (cast_zNum H ▸ a.2))
  obtain ⟨m,l,w⟩ := bumps H b
  obtain ⟨z',q'⟩ := Image.pair H.model (obj H i) (obj H m)
  have member := (p _).mpr ⟨i,m,q',w,.inl ix⟩
  obtain ⟨t,u⟩ := SetRank.total H.model (minima H.model (p.pairs H) e) member
  let t' := asOrd H t (ordinal H.model (p.pairs H) e u)
  have small : y < t' := (predecessors H.model (p.pairs H) e u _).mpr
    ⟨_,(PairLex.lt q q').mpr (.inr ⟨rfl,l⟩),v⟩
  exact lt_of_le_of_lt (next_le H small)
    (show t' < split H x (zNum H) from (g t).mpr ⟨z',u⟩)

theorem split_zero_omega (x : O H) (h : zero H < x) : omega H ≤ split H x (zNum H) := by
  by_contra! l
  let z := split H x (zNum H)
  have lt : zero H < z := h.trans_le (split_grows H _ _)
  have num : Mem V (obj H z).val H.omega := l
  rcases Val.Bounded.decompose H num with e|⟨p,m,s⟩
  · exact e (obj H (zero H)).val lt
  let p' : Old V := ⟨p,H.closed (obj H z).property m⟩
  let y := asOrd H p' (member_ord (ord H z) (x := p') m)
  have earlier : y < z := m
  have lt' : next H y < z := split_limit H earlier
  have val : Mem V (obj H (next H y)).val (obj H z).val := lt'
  rcases (s _).mp val with e|e
  · exact (lt_next H y).not_gt (show next H y < y from e)
  have eq : next H y = y := obj_inj H (Subtype.ext e)
  exact (lt_next H y).ne eq.symm

#print axioms split_grows
#print axioms split_limit
#print axioms split_zero_omega
end OmegaY.PTO.Gap.Thin.HeadClock
