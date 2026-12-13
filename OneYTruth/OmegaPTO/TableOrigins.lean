import OneYTruth.OmegaPTO.TableTickets

/-!
# Origins of positive cross-edge prices

Part III §4.2. Every required prefix at the source endpoint is already
ticketed, can be realized by the sender's own tail, or is precisely the
one possible predecessor ticket at the payment cut.
-/
namespace OmegaY.PTO
variable {K n r c u k i x y : Nat} {H s t m : Word K} {j : Fin K}

/-- Clipping an old maximum bounded by c fixes coordinates below c and
replaces exactly the occurrences of c by the new sender. -/
theorem Word.cross_clip (f : m.Fits c) (cu : c < u) (cx : c ≤ x) (xu : x < u)
    (j : Fin K) :
    Word.cut x (Word.shift c u m) j = if m j < c then m j else x := by
  change min (old c u (m j)) x = _
  split
  · next h => rw [old_lt h,min_eq_left (h.le.trans cx)]
  · next h =>
    rw [le_antisymm (f.2 j) (le_of_not_gt h),old_cut cu,min_eq_right xu.le]

namespace Table

variable {M : Table K}

inductive Origin (M : Table K) (c u k : Nat) (H : Word K)
    (i x y : Nat) (t : Word K) : Prop
  | direct : M i x u = ↑t → Origin M c u k H i x y t
  | debit (j : Fin K) : i = k → H.Last j → t = H.debit x j → Origin M c u k H i x y t
  | clip (m : Word K) : M i c y = ↑m →
      t = Word.cut x (Word.shift c u m) → Origin M c u k H i x y t

namespace Payment
variable (h : Payment r n M c u k H)
include h

theorem cross_origin (cx : c ≤ x) (xu : x < u) (cy : c ≤ y)
    (e : fire M c u k H i x (old c u y) = ↑t) :
    Origin M c u k H i x y t := by
  rw [fire_cross h.cu cx xu cy] at e
  rcases min_choice (leg M u k H i x) (Price.clip x (Price.shift c u (M i c y))) with l|l <;>
    rw [l] at e
  · unfold leg at e
    split at e
    · exact .direct e
    · split at e
      · next ik =>
        rcases min_choice (M i x u) (Word.delta H x) with a|a
        · rw [a] at e; exact .direct e
        · rw [a,Word.delta] at e
          split at e
          · next low => exact .debit _ ik low.choose_spec (WithBot.coe_eq_coe.mp e).symm
          · exact False.elim (WithBot.coe_ne_bot e.symm)
      · exact False.elim (WithBot.coe_ne_bot e.symm)
  · cases a : M i c y using WithBot.recBotCoe with
    | bot => rw [a] at e; exact False.elim (WithBot.coe_ne_bot e.symm)
    | coe m =>
      rw [a] at e
      exact .clip _ a (WithBot.coe_eq_coe.mp e).symm

theorem source_price (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (e : fire M c u k H i x (old c u y) = ↑t) :
    Edge n M i t x u ∧ (i < k ∨ i = k ∧ t < H) ∧ ↑t ≤ Price.shift c u (M i c y) := by
  have f := h.cross_valid ir cx xu cy yn _ e
  obtain ⟨q,g,v⟩ := (h.cross_iff ir cx xu cy yn f).mp e.ge
  exact ⟨⟨xu.le,h.un,f,q⟩,g,v⟩

theorem prefix_source (ir : i < r) (e : Edge n M i t x u)
    (j : Fin K) : Joined n M i (Word.head j t) x u :=
  (e.weaken (Word.head_below e.2.2.1.1 j)).joined h.toValid ir

theorem cut_source (ir : i < r) (e : Edge n M i t x u)
    (pay : i < k ∨ i = k ∧ t < H) (f : (Word.head j t).Fits c) :
    Joined n M i (Word.head j t) c u := by
  have low := (Word.head_below e.2.2.1.1 j).1
  have req : i < k ∨ i = k ∧ Word.head j t < H :=
    pay.imp_right fun p => ⟨p.1,low.trans_lt p.2⟩
  exact Edge.joined ⟨h.cu.le,h.un,f,h.paid_leg ir f req⟩ h.toValid ir

/-- All non-self prefixes of an exact crossing price come either from
a genuine table edge in the component of the sender, or from the single
prior prefix in the component of the cut. -/
theorem support (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (e : fire M c u k H i x (old c u y) = ↑t) (j : Fin K) :
    Joined n M i (Word.head j t) x u ∧
    (Ticket n M i j (Word.head j t) x ∨ t j = x ∨
      (i = k ∧ H.Last j ∧ Word.head j t = Word.prior H j ∧
        Joined n M i (Word.head j t) c u)) := by
  obtain ⟨src,low,_⟩ := h.source_price ir cx xu cy yn e
  have mem := h.prefix_source ir src j
  refine ⟨mem,?_⟩
  have give (m : Word K) (f : m.Fits c) (eq : Word.head j t = Word.head j m)
      (ticket : Ticket n M i j (Word.head j m) c) :
      Ticket n M i j (Word.head j t) x := by
    have fit : (Word.head j t).Fits c := eq.symm ▸ (Word.head_below f.1 j).2 _ f
    have cut := h.cut_source ir src low fit
    exact (show Ticket n M i j (Word.head j t) c by rw [eq]; exact ticket).move
      h.toValid ir (cut.trans mem.symm h.toValid ir)
  rcases h.cross_origin cx xu cy e with direct | ⟨a,rfl,last,rfl⟩ | ⟨m,mc,rfl⟩
  · exact .inl (ticket_of_edge h.toValid ir xu h.un direct j)
  · rcases lt_trichotomy j a with ja|rfl|aj
    · have eq : Word.head j (Word.debit H x a) = Word.head j H := by
        apply Word.head_eq
        intro l lj
        simp [Word.debit,lj.trans_lt ja]
      exact .inl (give H h.fits eq (h.prefix_ticket j))
    · have eq := (Word.prior_eq H j x).symm
      have fit : (Word.head j (Word.debit H x j)).Fits c := by
        rw [eq]
        exact (Word.prior_fit last.1 h.fits).mono
          ((Nat.sub_le _ _).trans (h.fits.2 _))
      exact .inr (.inr ⟨rfl,last,eq,h.cut_source ir src low fit⟩)
    · exact .inr (.inl (by simp [Word.debit,aj.not_gt,aj.ne']))
  · have f := h.shape ir cy yn _ mc
    by_cases a : m j < c
    · have eq : Word.head j (Word.cut x (Word.shift c u m)) = Word.head j m := by
        apply Word.head_eq
        intro l lj
        have b : m l < c := lt_of_le_of_lt (f.1 lj) a
        rw [Word.cross_clip f h.cu cx xu,if_pos b]
      have lt : c < y := by
        apply lt_of_le_of_ne cy
        rintro rfl
        have z := WithBot.coe_eq_coe.mp ((h.diag ir yn).symm.trans mc)
        rw [← z] at a
        exact Nat.lt_irrefl _ a
      exact .inl (give m f eq (ticket_of_edge h.toValid ir lt yn mc j))
    · exact .inr (.inl (by rw [Word.cross_clip f h.cu cx xu,if_neg a]))

end Payment
end Table
end OmegaY.PTO
#print axioms OmegaY.PTO.Table.Payment.support

