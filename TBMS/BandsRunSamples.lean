import TBMS.BandsRunBoundary
import TBMS.ProfileOrder

namespace TBMS.Bands
open TBMS.Native TBMS.Geometry
noncomputable section

theorem runBoundary_split {M : HeightModel} {d e t start : Ordinal} {xs : List Entry}
    (w : RunBoundary M d e t start (xs.map Prod.snd)) :
    ∃ p a tail, xs = p ++ a::tail ∧ start + wordHeight M (p.map Prod.snd) + M.height a.2 = t ∧
      M.height a.2 = d ∧ FirstHeightGE M e (tail.map Prod.snd) := by
  induction xs generalizing start with
  | nil => exact w.elim
  | cons a xs ih =>
    rcases w with ⟨ht,hd,hf⟩ | tail
    · exact ⟨[],a,xs,rfl,by simpa [wordHeight] using ht,hd,hf⟩
    · obtain ⟨p,b,ys,rfl,ht,hd,hf⟩ := ih tail
      exact ⟨a::p,b,ys,rfl,by simpa [wordHeight,add_assoc] using ht,hd,hf⟩

theorem runBoundary_intro (M : HeightModel) (d e t start : Ordinal) (p : List Entry)
    (a : Entry) (tail : List Entry) (ht : start + wordHeight M (p.map Prod.snd) + M.height a.2 = t)
    (hd : M.height a.2 = d) (hf : FirstHeightGE M e (tail.map Prod.snd)) :
    RunBoundary M d e t start ((p ++ a::tail).map Prod.snd) := by
  induction p generalizing start with
  | nil => exact .inl ⟨by simpa [wordHeight] using ht,hd,hf⟩
  | cons b p ih =>
    exact .inr (ih _ (by simpa [wordHeight,add_assoc] using ht))

/-- Immediately preceding a boundary, the whole finite grid has no other
endpoint. This condition remains meaningful when the boundary is a limit. -/
def Preceding (P : Ordinal → Prop) (s t : Ordinal) : Prop :=
  s < t ∧ ∀ u, P u → u < t → u ≤ s

theorem marked_prefix_end {M : HeightModel} {P : Ordinal → Prop} {p tail : List Entry}
    (zero : P 0) (h : Marked M P 0 ((p ++ tail).map Prod.snd)) :
    P (wordHeight M (p.map Prod.snd)) := by
  rw [List.map_append,marked_append] at h
  cases eq : p.map Prod.snd with
  | nil => simpa [wordHeight] using zero
  | cons a as =>
    have prop := ((marked_iff M P 0 _).mp h.1) as.length (by simp [eq])
    simpa [eq] using prop

theorem profile_split_left {M : HeightModel} {P : Ordinal → Prop} {u t : Ordinal}
    (zero : P 0) (gap : Preceding P u t) (p : List Entry) (a : Entry) (tail : List Entry)
    (pos : 0 < M.height a.2)
    (marker : Marked M P 0 ((p ++ a::tail).map Prod.snd))
    (atEnd : wordHeight M (p.map Prod.snd) + M.height a.2 = t) :
    profile M (p ++ a::tail) u = a.1 := by
  let start := wordHeight M (p.map Prod.snd)
  have lt : start < t := atEnd ▸ (by simpa [start] using add_lt_add_right pos start)
  have lo : start ≤ u := gap.2 _ (marked_prefix_end zero marker) lt
  have inside : u-start < M.height a.2 := (Ordinal.sub_lt_of_le lo).mpr (atEnd ▸ gap.1)
  have eq := profile_after_prefix M p (a::tail) (u-start)
  change profile M _ (start + (u-start)) = _ at eq
  rw [Ordinal.add_sub_cancel_of_le lo] at eq
  rw [eq]
  change (if _ then _ else _) = _
  rw [if_pos inside]

theorem profile_split_right (M : HeightModel) (p : List Entry) (a : Entry) (tail : List Entry) :
    profile M (p ++ a :: tail) (wordHeight M (p.map Prod.snd) + M.height a.2) = profile M tail 0 := by
  rw [profile_after_prefix]
  change (if M.height a.2 < M.height a.2 then _ else _) = _
  simp

theorem runBoundary_sample_drop {M : HeightModel} {d e u t : Ordinal} {xs : List Entry}
    {P : Ordinal → Prop} (zero : P 0) (gap : Preceding P u t)
    (positive : ∀ h, M.admits h → 0 < M.height h)
    (marker : Marked M P 0 (xs.map Prod.snd)) (stored : StoredColumn M xs)
    (rise : d < e) (w : RunBoundary M d e t 0 (xs.map Prod.snd)) :
    profile M xs t < profile M xs u := by
  obtain ⟨p,a,tail,rfl,ht,hd,high⟩ := runBoundary_split w
  rw [zero_add] at ht
  have ap := positive _ (stored.admitted a (by simp))
  rw [profile_split_left zero gap p a tail ap marker ht,← ht,profile_split_right]
  cases tail with
  | nil => exact stored.positive a (by simp)
  | cons b bs =>
    have bp := positive _ (stored.admitted b (by simp))
    have order := List.rel_of_pairwise_cons (List.pairwise_append.mp stored.ordered).2.1
      (List.mem_cons_self (a:=b) (l:=bs))
    have higher : M.height a.2 < M.height b.2 := hd ▸ rise.trans_le high
    have less : b.1 < a.1 := order.elim id (fun q => (not_lt_of_ge q.2 higher).elim)
    change (if 0 < M.height b.2 then b.1 else _) < a.1
    rwa [if_pos bp]

theorem grid_preceding {s : Finset Ordinal} (h0 : 0 ∉ s) {t z : Ordinal}
    (ht : t ∈ s) (hz : z ∈ s) (next : t < z) :
    ∃ i j : Fin s.card, i.val < j.val ∧ (starts s)[j.val]'(by simp) = t ∧
      Preceding (fun a => a = 0 ∨ a ∈ s) ((starts s)[i.val]'(by simp)) t := by
  obtain ⟨hi,rfl⟩ := upper_of_mem ht
  obtain ⟨hj,rfl⟩ := upper_of_mem hz
  have lt : hi < hj := (upper_increasing s).lt_iff_lt.mp next
  have inside : hi.val+1 < s.card := by have := hj.isLt; exact (Nat.succ_le_of_lt lt).trans_lt this
  let j : Fin s.card := ⟨hi.val+1,inside⟩
  have heq := start_at_index h0 (Or.inr (upper_mem s hi)) (by rw [boundaryIndex_upper]; exact inside)
  refine ⟨hi,j,by exact Nat.lt_succ_self _,by simpa only [boundaryIndex_upper] using heq,
    start_lt_upper s h0 hi,?_⟩
  intro u hu before
  by_contra! after
  have low := (start_lt_boundary h0 hi hu).mp after
  have high := (valid_boundary_lt h0 hu (.inr (upper_mem s hi))).mp before
  rw [boundaryIndex_upper] at high
  omega

private theorem pairwise_of_consecutive {α : Type*} {r : α → α → Prop}
    (trans : ∀ {x y z}, r x y → r y z → r x z) (xs : List α)
    (edge : ∀ p a b tail, xs = p ++ a :: b :: tail → r a b) : xs.Pairwise r := by
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b bs =>
      have left := edge [] a b bs rfl
      have tail : (b::bs).Pairwise r := pairwise_of_consecutive (r:=r) (fun h g => trans h g) (b::bs) (by
        intro p c d cs eqn
        exact edge (a::p) c d cs (congrArg (List.cons a) eqn))
      refine .cons (fun z hz => ?_) tail
      rcases List.mem_cons.mp hz with rfl | hz
      · exact left
      · exact trans left (List.rel_of_pairwise_cons tail hz)

theorem stored_order_of_consecutive (M : HeightModel) (xs : List Entry)
    (edge : ∀ p a b tail, xs = p ++ a :: b :: tail →
      b.1 < a.1 ∨ b.1 = a.1 ∧ M.height b.2 ≤ M.height a.2) :
    xs.Pairwise (fun a b => b.1 < a.1 ∨ b.1 = a.1 ∧ M.height b.2 ≤ M.height a.2) := by
  apply pairwise_of_consecutive _ xs edge
  rintro a b c (h | ⟨h,h'⟩) (g | ⟨g,g'⟩)
  · exact .inl (g.trans h)
  · exact .inl (g ▸ h)
  · exact .inl (h ▸ g)
  · exact .inr ⟨g.trans h,g'.trans h'⟩

end
end TBMS.Bands
