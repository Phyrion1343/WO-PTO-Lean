import OneYTruth.Gap.HeadSum

/-! Initial segments of products, with an arbitrary internal remainder. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct PairLex
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)
  {b x y n m : O H} {s t : Old V}

def Strip (b x n : O H) (s : Old V) :=
  ∀ z, Mem (part V) z s ↔ ∃ i j, Graph.Pair (part V) z (obj H i) (obj H j) ∧
    j < b ∧ (i < x ∨ i = x ∧ j < n)

theorem old_mem (i : Old V) (x : O H) :
    Mem (part V) i (obj H x) ↔ ∃ y : O H, y < x ∧ obj H y = i := by
  constructor
  · intro h
    exact ⟨asOrd H i (member_ord (ord H x) h),h,rfl⟩
  · rintro ⟨y,l,rfl⟩
    exact l

theorem strip (b x n : O H) (h : n < b) : ∃ s, Strip H b x n s := by
  obtain ⟨p,hp⟩ := TestGraphs.product H.model (obj H x) (obj H b)
  obtain ⟨q,hq⟩ := TestGraphs.fiber H.model (obj H x) (obj H n)
  obtain ⟨s,hs⟩ := combine H.model p q
  refine ⟨s,fun z => ?_⟩
  rw [hs,hp,hq]
  constructor
  · rintro (⟨i,hi,j,hj,r⟩|⟨j,hj,r⟩)
    · obtain ⟨u,l,rfl⟩ := (old_mem H _ _).mp hi
      obtain ⟨v,k,rfl⟩ := (old_mem H _ _).mp hj
      exact ⟨u,v,r,k,.inl l⟩
    · obtain ⟨v,k,rfl⟩ := (old_mem H _ _).mp hj
      exact ⟨x,v,r,k.trans h,.inr ⟨rfl,k⟩⟩
  · rintro ⟨i,j,r,hj,l|⟨rfl,l⟩⟩
    · exact .inl ⟨_,(lt_iff H _ _).mp l,_,(lt_iff H _ _).mp hj,r⟩
    · exact .inr ⟨_,(lt_iff H _ _).mp l,r⟩

theorem Strip.pairs (p : Strip H b x n s) : Pairs (part V) s := by
  intro z hz
  obtain ⟨i,j,q,_⟩ := (p z).mp hz
  exact ⟨_,_,q,ord H i,ord H j⟩

theorem Strip.segment (p : Strip H b x n s) (q : Strip H b y m t)
    (hn : n < b) (l : x < y ∨ x = y ∧ n < m) : ∃ z, PairLex.Segment (part V) s t z := by
  obtain ⟨z,r⟩ := Image.pair H.model (obj H x) (obj H n)
  refine ⟨z,(q _).mpr ⟨_,_,r,hn,l⟩,fun u => ?_⟩
  rw [p u,q u]
  constructor
  · rintro ⟨i,j,a,hj,k⟩
    refine ⟨⟨i,j,a,hj,?_⟩,(PairLex.lt a r).mpr ?_⟩
    · rcases k with k|⟨rfl,k⟩ <;> rcases l with l|⟨rfl,l⟩
      · exact .inl (k.trans l)
      · exact .inl k
      · exact .inl l
      · exact .inr ⟨rfl,k.trans l⟩
    · rw [PairLex.Before,← lt_iff,(obj_inj H).eq_iff,← lt_iff]
      exact k
  · rintro ⟨⟨i,j,a,hj,_⟩,k⟩
    rw [PairLex.lt a r,PairLex.Before,← lt_iff,(obj_inj H).eq_iff,← lt_iff] at k
    exact ⟨i,j,a,hj,k⟩

theorem stripSize (b x n : O H) (h : n < b) :
    ∃ z : O H, ∃ s, Strip H b x n s ∧ Size (part V) s (obj H z) := by
  obtain ⟨s,h⟩ := strip H b x n h
  obtain ⟨z,t⟩ := size H.model (h.pairs H)
  exact ⟨asOrd H z (t.ord H.model (h.pairs H)),s,h,t⟩

noncomputable def pack (b x n : O H) (h : n < b) := (stripSize H b x n h).choose

theorem pack_lt (hn : n < b) (hm : m < b) (l : x < y ∨ x = y ∧ n < m) :
    pack H b x n hn < pack H b y m hm := by
  obtain ⟨s,p,h⟩ := (stripSize H b x n hn).choose_spec
  obtain ⟨t,q,g⟩ := (stripSize H b y m hm).choose_spec
  obtain ⟨z,r⟩ := Strip.segment H p q hn l
  rw [lt_iff]
  exact r.less H.model (q.pairs H) h g

noncomputable def split (x : O H) (n : Num V) :=
  pack H (omega H) x (cast H n) (num_lt_omega H n)

theorem split_lt {i j : Num V} (l : x < y ∨ x = y ∧ Mem V i.val j.val) :
    split H x i < split H y j :=
  pack_lt H _ _ l

/-- ω²·x + ω·i + j for internal i,j. -/
noncomputable def refineAt (x : O H) (i j : Num V) := split H (split H x i) j

theorem refine_lt {i j u v : Num V}
    (l : x < y ∨ x = y ∧ (Mem V i.val u.val ∨ i = u ∧ Mem V j.val v.val)) :
    refineAt H x i j < refineAt H y u v := by
  apply split_lt
  rcases l with l|⟨rfl,l|⟨rfl,l⟩⟩
  · exact .inl (split_lt H (.inl l))
  · exact .inl (split_lt H (.inr ⟨rfl,l⟩))
  · exact .inr ⟨rfl,l⟩

#print axioms pack_lt
#print axioms refine_lt
end OmegaY.PTO.Gap.Thin.HeadClock
