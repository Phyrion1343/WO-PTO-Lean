import TBMS.Native
import Mathlib.SetTheory.Ordinal.Principal

/-! Pointwise ordinal-row semantics for the native two-pointer column operations. -/
namespace TBMS.Bands

open TBMS.Native

/-- Conditions on the particular certified collection of height expressions
used in a band computation. Neither order preservation nor principality is
required outside that collection. -/
structure HeightModel where
  admits : Expr → Prop
  height : Expr → Ordinal
  principal : ∀ h, admits h → Ordinal.IsPrincipal (· + ·) (height h)
  comparison : ∀ x y, admits x → admits y → match cmp x y with
    | .lt => height x < height y
    | .eq => height x = height y
    | .gt => height y < height x

/-- The first stage contains only the single empty physical column as a
height. Its band coordinates are the ordinary natural-number rows. -/
def oneRowModel : HeightModel where
  admits h := h = one
  height _ := 1
  principal _ _ := Ordinal.isPrincipal_add_one
  comparison := by rintro x y rfl rfl; rfl

noncomputable section

private def interval (a : Ordinal) (v : Nat) (tail : Ordinal → Nat) (t : Ordinal) : Nat :=
  if t < a then v else tail (t - a)

def profile (M : HeightModel) : List Entry → Ordinal → Nat
  | [], _ => 0
  | (v, h) :: xs, t => interval (M.height h) v (profile M xs) t

theorem profile_oneRowModel (es : List Entry) (n : Nat) :
    profile oneRowModel es n = (es[n]?.map Prod.fst).getD 0 := by
  induction es generalizing n with
  | nil => simp [profile]
  | cons e es ih =>
    cases n with
    | zero => simp [profile, interval, oneRowModel]
    | succ n =>
      have shift : ((n+1 : Nat) : Ordinal) = 1 + (n : Ordinal) := by
        rw [Nat.add_comm n 1, Nat.cast_add, Nat.cast_one]
      change (if ((n+1 : Nat) : Ordinal) < 1 then e.1
        else profile oneRowModel es (((n+1 : Nat) : Ordinal) - 1)) = _
      rw [shift, if_neg (not_lt.mpr le_self_add), Ordinal.add_sub_cancel]
      exact ih n

def supportMask (M : HeightModel) : Vertical → Ordinal → Nat
  | [], _ => 0
  | h :: hs, t => interval (M.height h) 1 (supportMask M hs) t

def Admitted (M : HeightModel) (entries : List Entry) : Prop :=
  ∀ e ∈ entries, M.admits e.2

private theorem shift_interval {a b : Ordinal}
    (hb : Ordinal.IsPrincipal (· + ·) b) (hab : a < b)
    (y : Nat) (g : Ordinal → Nat) (t : Ordinal) :
    interval b y g (a + t) = interval b y g t := by
  by_cases ht : t < b
  · simp [interval, ht, hb hab ht]
  · rw [hb.add_eq_right_of_le hab (le_of_not_gt ht)]

private theorem merge_lt (op : Nat → Nat → Nat) {a b : Ordinal}
    (hb : Ordinal.IsPrincipal (· + ·) b) (hab : a < b)
    (x y : Nat) (f g : Ordinal → Nat) (t : Ordinal) :
    interval a (op x y) (fun s => op (f s) (interval b y g s)) t =
      op (interval a x f t) (interval b y g t) := by
  by_cases ht : t < a
  · simp [interval, ht, ht.trans hab]
  · have eq := shift_interval hb hab y g (t-a)
    rw [Ordinal.add_sub_cancel_of_le (le_of_not_gt ht)] at eq
    simpa only [interval, ht, ↓reduceIte] using congrArg (op (f (t-a))) eq.symm

private theorem merge_gt (op : Nat → Nat → Nat) {a b : Ordinal}
    (ha : Ordinal.IsPrincipal (· + ·) a) (hba : b < a)
    (x y : Nat) (f g : Ordinal → Nat) (t : Ordinal) :
    interval b (op x y) (fun s => op (interval a x f s) (g s)) t =
      op (interval a x f t) (interval b y g t) :=
  merge_lt (fun y x => op x y) ha hba y x g f t

private theorem merge_eq (op : Nat → Nat → Nat) (a : Ordinal)
    (x y : Nat) (f g : Ordinal → Nat) (t : Ordinal) :
    interval a (op x y) (fun s => op (f s) (g s)) t =
      op (interval a x f t) (interval a y g t) := by
  by_cases ht : t < a <;> simp [interval, ht]

/-- The emitted entries add the two coefficient functions at every ordinal
row, including when the heads have different infinite heights. -/
theorem profile_columnAdd (M : HeightModel) (xs ys : List Entry)
    (hx : Admitted M xs) (hy : Admitted M ys) :
    ∀ t, profile M (columnAdd xs ys) t = profile M xs t + profile M ys t := by
  cases xs with
  | nil => simp [columnAdd, profile]
  | cons a as =>
    cases ys with
    | nil => simp [columnAdd, profile]
    | cons b bs =>
      have ax := hx a (.head _)
      have by' := hy b (.head _)
      have as' : Admitted M as := fun e he => hx e (.tail a he)
      have bs' : Admitted M bs := fun e he => hy e (.tail b he)
      have ord := M.comparison a.2 b.2 ax by'
      intro t
      rw [columnAdd]
      cases c : cmp a.2 b.2 with
      | lt =>
        simp only [c] at ord
        simpa only [profile, interval, profile_columnAdd M as (b :: bs) as' hy] using
          merge_lt (· + ·) (M.principal b.2 by') ord a.1 b.1 (profile M as) (profile M bs) t
      | eq =>
        simp only [c] at ord
        simpa only [profile, interval, profile_columnAdd M as bs as' bs', ord] using
          merge_eq (· + ·) (M.height b.2) a.1 b.1 (profile M as) (profile M bs) t
      | gt =>
        simp only [c] at ord
        simpa only [profile, interval, profile_columnAdd M (a :: as) bs hx bs'] using
          merge_gt (· + ·) (M.principal a.2 ax) ord a.1 b.1 (profile M as) (profile M bs) t
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all <;> omega

private def cut (x y : Nat) : Nat := if y = 0 then 0 else x

private theorem cut_one (v : Nat) : cut v 1 = v := rfl

/-- Truncation keeps exactly the part of the column covered by the vertical word. -/
private theorem profile_truncate_aux (M : HeightModel) (xs : List Entry) (ys : Vertical)
    (hx : Admitted M xs) (hy : ∀ h ∈ ys, M.admits h) :
    ∀ t, profile M (columnTruncate xs ys) t =
      cut (profile M xs t) (supportMask M ys t) := by

  cases xs with
  | nil =>
    intro t
    simp [columnTruncate, profile, cut]
  | cons a as =>
    cases ys with
    | nil => simp [columnTruncate, supportMask, profile, cut]
    | cons b bs =>
      have ax := hx a (.head _)
      have by' := hy b (.head _)
      have as' : Admitted M as := fun e he => hx e (.tail a he)
      have bs' : ∀ h ∈ bs, M.admits h := fun e he => hy e (.tail b he)
      have ord := M.comparison a.2 b ax by'
      intro t
      rw [columnTruncate]
      cases c : cmp a.2 b with
      | lt =>
        simp only [c] at ord
        simpa only [profile, supportMask, interval, profile_truncate_aux M as (b :: bs) as' hy,
          cut_one] using
          merge_lt cut (M.principal b by') ord a.1 1 (profile M as) (supportMask M bs) t
      | eq =>
        simp only [c] at ord
        simpa only [profile, supportMask, interval, profile_truncate_aux M as bs as' bs', ord,
          cut_one] using
          merge_eq cut (M.height b) a.1 1 (profile M as) (supportMask M bs) t
      | gt =>
        simp only [c] at ord
        simpa only [profile, supportMask, interval, profile_truncate_aux M (a :: as) bs hx bs',
          cut_one] using
          merge_gt cut (M.principal a.2 ax) ord a.1 1 (profile M as) (supportMask M bs) t
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all <;> omega

/-- Pointwise value of the truncated column. -/
theorem profile_columnTruncate (M : HeightModel) (xs : List Entry) (ys : Vertical)
    (hx : Admitted M xs) (hy : ∀ h ∈ ys, M.admits h) (t : Ordinal) :
    profile M (columnTruncate xs ys) t =
      if supportMask M ys t = 0 then 0 else profile M xs t :=
  profile_truncate_aux M xs ys hx hy t

def wordHeight (M : HeightModel) : Vertical → Ordinal
  | [] => 0
  | h :: hs => M.height h + wordHeight M hs

theorem wordHeight_append (M : HeightModel) (a b : Vertical) :
    wordHeight M (a ++ b) = wordHeight M a + wordHeight M b := by
  induction a with
  | nil => simp [wordHeight]
  | cons h a ih => simp [wordHeight, ih, add_assoc]

private theorem wordHeight_lt (M : HeightModel) (xs : Vertical) {bound : Ordinal}
    (hp : Ordinal.IsPrincipal (· + ·) bound) (pos : 0 < bound)
    (h : ∀ x ∈ xs, M.height x < bound) : wordHeight M xs < bound := by
  induction xs with
  | nil => exact pos
  | cons x xs ih => exact hp (h x (.head _)) (ih (fun y hy => h y (.tail x hy)))

/-- Canonical height words compare by their ordinal sums under the original
recursive lexicographic vertical comparison. -/
theorem verticalCmp_spec (M : HeightModel) (positive : ∀ x, M.admits x → 0 < M.height x)
    (a b : Vertical) (ad : ∀ h ∈ a, M.admits h) (bd : ∀ h ∈ b, M.admits h)
    (ac : a.Pairwise (fun x y => M.height y ≤ M.height x))
    (bc : b.Pairwise (fun x y => M.height y ≤ M.height x)) :
    match verticalCmp a b with
    | .lt => wordHeight M a < wordHeight M b
    | .eq => wordHeight M a = wordHeight M b
    | .gt => wordHeight M b < wordHeight M a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact (positive y (bd y (.head _))).trans_le le_self_add
  | cons x xs ih =>
    cases b with
    | nil => exact (positive x (ad x (.head _))).trans_le le_self_add
    | cons y ys =>
      have hx := ad x (.head _)
      have hy := bd y (.head _)
      have ord := M.comparison x y hx hy
      have comp : verticalCmp (x :: xs) (y :: ys) =
          match cmp x y with
          | .eq => verticalCmp xs ys | d => d := rfl
      rw [comp]
      cases heads : cmp x y with
      | lt =>
        simp only [heads] at ord
        refine lt_of_lt_of_le ?_ le_self_add
        apply wordHeight_lt M _ (M.principal y hy) (positive y hy)
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact ord
        · exact (List.pairwise_cons.mp ac).1 _ mem |>.trans_lt ord
      | gt =>
        simp only [heads] at ord
        refine lt_of_lt_of_le ?_ le_self_add
        apply wordHeight_lt M _ (M.principal x hx) (positive x hx)
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact ord
        · exact (List.pairwise_cons.mp bc).1 _ mem |>.trans_lt ord
      | eq =>
        simp only [heads] at ord
        have rest := ih ys (fun z hz => ad z (.tail x hz)) (fun z hz => bd z (.tail y hz))
          (List.pairwise_cons.mp ac).2 (List.pairwise_cons.mp bc).2
        cases code : verticalCmp xs ys <;> simp_all [wordHeight]

/-- The original absorption loop on height words evaluates to ordinal
addition. The discarded suffix is justified by the principal right head. -/
theorem wordHeight_verticalAdd (M : HeightModel) (a b : Vertical)
    (ha : ∀ h ∈ a, M.admits h) (hb : ∀ h ∈ b, M.admits h) :
    wordHeight M (verticalAdd a b) = wordHeight M a + wordHeight M b := by
  cases b with
  | nil => simp [verticalAdd, wordHeight]
  | cons y ys =>
    induction a using List.reverseRecOn with
    | nil => simp [verticalAdd, wordHeight]
    | append_singleton a x ih =>
      have hx := ha x (by simp)
      have hy := hb y (.head _)
      have ha' : ∀ h ∈ a, M.admits h := fun h hh => ha h (by simp [hh])
      by_cases small : cmp x y = .lt
      · have ltXY : M.height x < M.height y := by
          simpa only [small] using M.comparison x y hx hy
        have trim : verticalAdd (a ++ [x]) (y :: ys) = verticalAdd a (y :: ys) := by
          simp [verticalAdd, small]
        rw [trim, ih ha', wordHeight_append]
        simp [wordHeight, add_assoc, ← add_assoc (M.height x) (M.height y),
          (M.principal y hy).add_eq_right ltXY]
      · have keep : verticalAdd (a ++ [x]) (y :: ys) = (a ++ [x]) ++ y :: ys := by
          simp [verticalAdd, small]
        rw [keep, wordHeight_append]

theorem supportMask_eq (M : HeightModel) (hs : Vertical) (t : Ordinal) :
    supportMask M hs t = if t < wordHeight M hs then 1 else 0 := by
  induction hs generalizing t with
  | nil => simp [wordHeight, supportMask]
  | cons h hs ih =>
    by_cases ht : t < M.height h
    · have whole : t < M.height h + wordHeight M hs := ht.trans_le le_self_add
      simp [wordHeight, supportMask, interval, ht, whole]
    · by_cases whole : t < M.height h + wordHeight M hs <;>
        simp [wordHeight, supportMask, interval, ht, ih, Ordinal.sub_lt_of_le (le_of_not_gt ht), whole]

private theorem admitted_truncate (M : HeightModel) (xs : List Entry) (ys : Vertical)
    (hx : Admitted M xs) (hy : ∀ h ∈ ys, M.admits h) : Admitted M (columnTruncate xs ys) := by
  cases xs with
  | nil => simp [columnTruncate, Admitted]
  | cons a as =>
    cases ys with
    | nil => simp [columnTruncate, Admitted]
    | cons b bs =>
      have ax := hx a (.head _)
      have by' := hy b (.head _)
      have as' : Admitted M as := fun e he => hx e (.tail a he)
      have bs' : ∀ h ∈ bs, M.admits h := fun e he => hy e (.tail b he)
      rw [columnTruncate]
      cases cmp a.2 b with
      | lt => simpa [Admitted, ax] using admitted_truncate M as (b :: bs) as' hy
      | eq => simpa [Admitted, by'] using admitted_truncate M as bs as' bs'
      | gt => simpa [Admitted, by'] using admitted_truncate M (a :: as) bs hx bs'
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all <;> omega

private theorem entries_foldl (es : List Entry) (c : Column) :
    (es.foldl (fun d e => d.snoc e.1 e.2) c).entries = c.entries ++ es := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih => simp [ih, Column.entries]

private theorem profile_scaled (M : HeightModel) (xs : List Entry) (w : Nat) (t : Ordinal) :
    profile M (xs.map (fun e => (e.1*w, e.2))) t = profile M xs t * w := by
  induction xs generalizing t with
  | nil => simp [profile]
  | cons e es ih =>
    by_cases ht : t < M.height e.2 <;> simp [profile, interval, ht, ih]

/-- Native copied coefficients on every row: add the scaled offset precisely
below this column's ascension threshold. -/
theorem profile_copyColumn (M : HeightModel) (c : Column) (off : List Entry)
    (threshold : Vertical) (w : Nat) (hc : Admitted M c.entries)
    (ho : Admitted M off) (ht : ∀ h ∈ threshold, M.admits h) (t : Ordinal) :
    profile M (copyColumn c off threshold w).entries t =
      profile M c.entries t +
        if t < wordHeight M threshold then profile M off t * w else 0 := by
  have hscaled : Admitted M ((columnTruncate off threshold).map (fun e => (e.1*w, e.2))) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact admitted_truncate M off threshold ho ht d hd
  simp only [copyColumn, Column.ofEntries, entries_foldl, Column.entries, List.nil_append]
  rw [profile_columnAdd M _ _ hc hscaled, profile_scaled, profile_columnTruncate M _ _ ho ht,
    supportMask_eq]
  by_cases inside : t < wordHeight M threshold <;> simp [inside]

end
end TBMS.Bands
