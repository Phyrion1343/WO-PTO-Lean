import OneYTruth.OmegaPTO.TableOrigins

/-!
# Recovering all three kinds of threshold components

Old components survive exactly. For a threshold wholly to the left of
the old cut, the threshold on the old side is the coordinatewise cap
at c. For a new threshold, a component meeting both sides is determined
by the old components of u and c on the respective sides.
-/
namespace OmegaY.PTO

variable {K n r c u i k x y a b : Nat} {H s t m : Word K} {M : Table K}

namespace Word

/-- A first new label and every subsequent coordinate are rounded to c.
Here all entries of t are below u, so this equals the pointwise cap. -/
theorem cut_old (f : t.Fits x) (xu : x < u) (h : Monotone (ofLex m)) :
    t ≤ shift c u m ↔ cut c t ≤ m := by
  constructor
  · intro e
    by_contra! no
    obtain ⟨j,p,g⟩ := no
    change m j < min (t j) c at g
    obtain ⟨jt,jc⟩ := lt_min_iff.mp g
    apply e.not_gt
    refine ⟨j,fun l lj => ?_,?_⟩
    · have l' : m l < c := lt_of_le_of_lt (h lj.le) jc
      have pre := p l lj
      change m l = min (t l) c at pre
      change old c u (m l) = t l
      rw [old_lt l']
      omega
    · change old c u (m j) < t j
      rwa [old_lt jc]
  · intro e
    apply le_trans _ ((shift_strict c u).monotone e)
    apply Pi.toLex_monotone
    intro l
    have := f.2 l
    change t l ≤ old c u (min (t l) c)
    unfold old
    split <;> omega

theorem new_earlier {j : Fin K} (f : t.Fits x) (g : H.Fits c) (cj : c ≤ t j)
    (lt : t < H) : ∃ i, i < j ∧ (∀ l, l < i → t l = H l) ∧ t i < H i := by
  obtain ⟨i,e,v⟩ := lt
  refine ⟨i,?_,e,v⟩
  by_contra! ji
  exact (lt_of_lt_of_le v (g.2 i)).not_ge (cj.trans (f.1 ji))

theorem unshift_fit (f : Fits (shift c u t) (old c u a)) : Fits t a := by
  constructor
  · intro i j ij
    exact (old_strict c u).le_iff_le.mp (f.1 ij)
  · exact fun i => (old_strict c u).le_iff_le.mp (f.2 i)

theorem fit_old_iff (f : t.Fits x) (xu : x < u) :
    Fits t (old c u a) ↔ Fits (cut c t) a := by
  constructor
  · intro e
    refine ⟨(cut_fits f c).1,fun i => ?_⟩
    have l := e.2 i
    change min (t i) c ≤ a
    unfold old at l
    split at l <;> omega
  · intro e
    refine ⟨f.1,fun i => ?_⟩
    have l := e.2 i
    change min (t i) c ≤ a at l
    have := f.2 i
    unfold old
    split <;> omega

end Word

namespace Table
namespace Payment
variable (h : Payment r n M c u k H)
include h

theorem real_old_edge (ir : i < r) :
    Edge (n+(u-c)) (fire M c u k H) i (Word.shift c u t) (old c u a) (old c u b) ↔
      Edge n M i t a b := by
  have bn : old c u b < n+(u-c) ↔ b < n := by
    have cu := h.cu
    have un := h.un
    unfold old
    split <;> omega
  constructor
  · rintro ⟨ab,v,f,e⟩
    have le := (old_strict c u).le_iff_le.mp ab
    exact ⟨le,bn.mp v,Word.unshift_fit f,(h.old_preserved ir le (bn.mp v)).mp e⟩
  · rintro ⟨ab,v,f,e⟩
    exact ⟨(old_strict c u).monotone ab,bn.mpr v,f.shift _ _,(h.old_preserved ir ab v).mpr e⟩

theorem old_only (ir : i < r) (j : Fin K) (l : c ≤ t j) :
    Joined (n+(u-c)) (fire M c u k H) i (Word.shift c u t) (old c u a) (old c u b) ↔
      Joined n M i t a b := by
  constructor
  · rintro ⟨z,f,g⟩
    have e : u ≤ z := by
      rw [← old_cut h.cu]
      exact ((old_strict c u).monotone l).trans (f.2.2.1.2 j)
    obtain ⟨w,_,_,rfl⟩ := tail_old h.cu e (f.1.trans_lt f.2.1)
    exact ⟨w,(h.real_old_edge ir).mp f,(h.real_old_edge ir).mp g⟩
  · rintro ⟨z,f,g⟩
    exact ⟨_,(h.real_old_edge ir).mpr f,(h.real_old_edge ir).mpr g⟩

theorem left_component (xu : x < u) (yu : y < u) :
    Joined (n+(u-c)) (fire M c u k H) i t x y ↔ Joined n M i t x y := by
  have e {a b} (bu : b < u) :
      Edge (n+(u-c)) (fire M c u k H) i t a b ↔ Edge n M i t a b := by
    have bn := bu.trans h.un
    simp only [Edge,fire_internal bu,bn,bn.trans_le (Nat.le_add_right _ _)]
  exact exists_congr fun _ => and_congr (e xu) (e yu)

theorem old_edge (ir : i < r) (f : t.Fits x) (xu : x < u) :
    Edge (n+(u-c)) (fire M c u k H) i t (old c u a) (old c u b) ↔
      Edge n M i (Word.cut c t) a b := by
  have bn : old c u b < n+(u-c) ↔ b < n := by
    have cu := h.cu
    have un := h.un
    unfold old
    split <;> omega
  simp only [Edge,(old_strict c u).le_iff_le,bn,Word.fit_old_iff f xu]
  apply and_congr_right
  intro ab
  apply and_congr_right
  intro v
  apply and_congr_right
  intro _
  rw [h.toValid.fire_old h.cu ir ab v]
  have valid := h.shape ir ab v
  cases w : M i a b using WithBot.recBotCoe with
  | bot => simp [Price.shift]
  | coe l =>
    simp only [Price.shift,WithBot.map_coe,WithBot.coe_le_coe]
    exact Word.cut_old f xu (valid l w).1

theorem right_component (ir : i < r) (f : t.Fits x) (xu : x < u) :
    Joined (n+(u-c)) (fire M c u k H) i t (old c u a) (old c u b) ↔
      Joined n M i (Word.cut c t) a b := by
  constructor
  · rintro ⟨z,p,q⟩
    by_cases zc : z < c
    · have e := old_lt (u := u) zc
      rw [← e] at p q
      exact ⟨z,(h.old_edge ir f xu).mp p,(h.old_edge ir f xu).mp q⟩
    by_cases zu : z < u
    · have leg {y} (w : Edge (n+(u-c)) (fire M c u k H) i t z (old c u y)) :
          Edge n M i (Word.cut c t) c y := by
        have cy : c ≤ y := by
          by_contra! no
          have e := w.1
          rw [old_lt no] at e
          omega
        have yn : y < n := by
          have e := w.2.1
          rw [old_ge cy] at e
          omega
        have l := ((h.cross_iff ir (le_of_not_gt zc) zu cy yn w.2.2.1).mp w.2.2.2).2.2
        apply (h.old_edge ir f xu).mp
        refine ⟨(old_strict c u).monotone cy,w.2.1,w.2.2.1.mono ?_,?_⟩
        · rw [old_cut h.cu]; exact zu.le
        · rwa [h.toValid.fire_old h.cu ir cy yn]
      exact ⟨c,leg p,leg q⟩
    · obtain ⟨w,_,_,rfl⟩ := tail_old h.cu (le_of_not_gt zu) (p.1.trans_lt p.2.1)
      exact ⟨w,(h.old_edge ir f xu).mp p,(h.old_edge ir f xu).mp q⟩
  · rintro ⟨z,p,q⟩
    exact ⟨_,(h.old_edge ir f xu).mpr p,(h.old_edge ir f xu).mpr q⟩

end Payment
end Table
end OmegaY.PTO
#print axioms OmegaY.PTO.Table.Payment.old_only
#print axioms OmegaY.PTO.Table.Payment.right_component

