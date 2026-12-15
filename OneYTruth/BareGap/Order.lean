import OneYTruth.BareGap.Batch

/-! The limit order on permanent names. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m : ℕ}

def stage (r m : Nat) : Nat → Batch r m
  | 0 => Batch.seed r m
  | t+1 => (stage r m t).next (schedule t)

theorem stage_succ (r m t : Nat) :
    stage r m (t+1) = (stage r m t).next (schedule t) := by rw [stage]

theorem stage_fire {a : Request} {t : Nat} (ha : schedule t = a)
    (h : (stage r m t).Allowed a) :
    stage r m (t+1) = (stage r m t).fire a h := by
  rw [stage_succ, ha, Batch.next, dif_pos h]

theorem width_mono {s t : Nat} (h : s ≤ t) :
    (stage r m s).width ≤ (stage r m t).width := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [stage_succ]; exact Nat.le_trans ih (Batch.next_width _ _)

theorem prepare {s t : ℕ} (h : s ≤ t) :
    ∃ e, Scores.Prepare r (stage r m s).width (stage r m s).D (stage r m t).width
      (stage r m t).D e ∧ ∀ x, x < (stage r m s).width → (stage r m t).pos x = e ((stage r m s).pos x) := by
  induction h with
  | refl => exact ⟨id,.refl,fun _ _ => rfl⟩
  | @step t h ih =>
    obtain ⟨f,p,g⟩ := ih
    rw [stage_succ]
    obtain ⟨e,q,u⟩ := (stage r m t).next_step (schedule t)
    exact ⟨_,p.trans q,fun x b => by rw [u x (b.trans_le (width_mono h)),g x b]; rfl⟩

theorem before_iff {s t x y : Nat} (h : s ≤ t)
    (hx : x < (stage r m s).width) (hy : y < (stage r m s).width) :
    (stage r m t).Before x y ↔ (stage r m s).Before x y := by
  obtain ⟨e,p,u⟩ := prepare (r:=r) (m:=m) h
  unfold Batch.Before
  rw [u x hx,u y hy]
  exact ⟨fun j => ⟨hx,hy,lt_of_not_ge (fun l => j.2.2.not_ge (p.mono l))⟩,
    fun j => ⟨hx.trans_le (width_mono h),hy.trans_le (width_mono h),p.strict j.2.2⟩⟩

def Dot (r m : Nat) := { i : Nat // ∃ t, i < (stage r m t).width }

namespace Dot

def name (x : Dot r m) : Nat := x.val

theorem born (x : Dot r m) : ∃ t, x.name < (stage r m t).width := x.property

theorem ext {x y : Dot r m} (h : x.name = y.name) : x = y := Subtype.ext h

def Alive (x : Dot r m) (t : Nat) : Prop := x.name < (stage r m t).width

theorem Alive.mono {x : Dot r m} {s t : Nat} (h : x.Alive s) (hst : s ≤ t) :
    x.Alive t := Nat.lt_of_lt_of_le h (width_mono hst)

theorem born_by (f : Nat → Dot r m) (n : Nat) :
    ∃ t, ∀ i, i < n → (f i).Alive t := by
  induction n with
  | zero => exact ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := (f n).born
    refine ⟨max s t, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · subst i
      exact Alive.mono ht (Nat.le_max_right _ _)
    · exact (hs i hl).mono (Nat.le_max_left _ _)

end Dot

def lt (x y : Dot r m) : Prop := ∃ t, (stage r m t).Before x.name y.name

variable {x y z : Dot r m} {t : Nat}

theorem lt_at (hx : x.Alive t) (hy : y.Alive t) (h : lt x y) :
    (stage r m t).Before x.name y.name := by
  obtain ⟨s,hs⟩ := h
  rcases Nat.le_total t s with le | le
  · exact (before_iff le hx hy).mp hs
  · exact (before_iff le hs.1 hs.2.1).mpr hs

theorem lt_irrefl (x : Dot r m) : ¬lt x x := by
  rintro ⟨_,h⟩
  exact Nat.lt_irrefl _ h.2.2

theorem lt_trans (h : lt x y) (g : lt y z) : lt x z := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  have a := (before_iff (Nat.le_max_left s t) hs.1 hs.2.1).mpr hs
  have b := (before_iff (Nat.le_max_right s t) ht.1 ht.2.1).mpr ht
  exact ⟨max s t,a.1,b.2.1,Nat.lt_trans a.2.2 b.2.2⟩

theorem lt_total (x y : Dot r m) : lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨s,hs⟩ := x.born
  obtain ⟨t,ht⟩ := y.born
  have a := Nat.lt_of_lt_of_le hs (width_mono (Nat.le_max_left s t))
  have b := Nat.lt_of_lt_of_le ht (width_mono (Nat.le_max_right s t))
  rcases Nat.lt_trichotomy ((stage r m (max s t)).pos x.name)
      ((stage r m (max s t)).pos y.name) with h | h | h
  · exact .inl ⟨_,a,b,h⟩
  · exact .inr (.inl (Dot.ext ((stage r m (max s t)).unique a b h)))
  · exact .inr (.inr ⟨_,b,a,h⟩)


noncomputable instance : LinearOrder (Dot r m) := by
  classical
  letI : IsStrictTotalOrder (Dot r m) lt :=
    { irrefl := lt_irrefl
      trans := fun _ _ _ => lt_trans
      trichotomous := fun a b h k => ((lt_total a b).resolve_left h).resolve_right k }
  exact linearOrderOfSTO lt


end OneY.PairPTO.Ribbon
