import TBMS.RowCarriers
import TBMS.NativePaths
import TBMS.ProfileOrder

/-! The fixed-prefix floor argument. The lexicographic tuple is ordered
from the original bottom value down to one. Its lower-priority coordinates
may increase after a successor step with a taller bad root. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Native Relation
noncomputable section

abbrev rows (M : HeightModel) (c : Column) := profile M c.entries

def span (M : HeightModel) (xs : List Entry) := wordHeight M (xs.map Prod.snd)

theorem profile_eq_zero_above (M : HeightModel) (xs : List Entry) {t : Ordinal}
    (endBelow : span M xs ≤ t) : profile M xs t = 0 := by
  induction xs generalizing t with
  | nil => rfl
  | cons e xs ih =>
    change M.height e.2 + span M xs ≤ t at endBelow
    have h : M.height e.2 ≤ t := le_self_add.trans endBelow
    change (if t < M.height e.2 then _ else profile M xs (t-M.height e.2)) = _
    rw [if_neg h.not_gt]
    exact ih (not_lt.mp (fun contra => endBelow.not_gt ((Ordinal.sub_lt_of_le h).mp contra)))

private theorem profile_bound (M : HeightModel) (xs : List Entry) (k : Nat)
    (hk : ∀ e ∈ xs, e.1 ≤ k) (t : Ordinal) : profile M xs t ≤ k := by
  induction xs generalizing t with
  | nil => exact Nat.zero_le _
  | cons e xs ih =>
    change (if t < M.height e.2 then _ else profile M xs (t - M.height e.2)) ≤ _
    split
    · exact hk _ (.head _)
    · exact ih (fun u hu => hk u (.tail _ hu)) _

theorem profile_antitone (M : HeightModel) {xs : List Entry} (h : StoredColumn M xs) :
    Antitone (profile M xs) := by
  induction xs with
  | nil => exact fun _ _ _ => le_rfl
  | cons e es ih =>
    have ord := (List.pairwise_cons.mp h.ordered).1
    have tail : StoredColumn M es :=
      ⟨fun a ha => h.admitted a (.tail _ ha),fun a ha => h.positive a (.tail _ ha),h.ordered.tail⟩
    intro i j hij
    change (if j < M.height e.2 then e.1 else profile M es (j-M.height e.2)) ≤
      (if i < M.height e.2 then e.1 else profile M es (i-M.height e.2))
    by_cases hi : i < M.height e.2
    · rw [if_pos hi]
      split
      · exact le_rfl
      · exact profile_bound M es _ (fun a ha => (ord a ha).elim Nat.le_of_lt (fun z => z.1.le)) _
    · rw [if_neg hi,if_neg (fun hj => hi (hij.trans_lt hj))]
      exact ih tail (Ordinal.sub_le.mpr (hij.trans (Ordinal.sub_le.mp le_rfl)))

/-- The first row at which a column has value strictly below k. For k>0
this ordinal exists because the column has bounded finite support. -/
def threshold (M : HeightModel) (c : Column) (k : Nat) : Ordinal :=
  sInf {t : Ordinal | rows M c t < k}

theorem threshold_spec {M : HeightModel} {c : Column} (hc : StoredColumn M c.entries)
    {k : Nat} (hk : 0 < k) (t : Ordinal) : t < threshold M c k ↔ k ≤ rows M c t := by
  let S := {a : Ordinal | rows M c a < k}
  have inhabited : S.Nonempty := ⟨span M c.entries, by
    change profile M c.entries _ < k
    rwa [profile_eq_zero_above M c.entries le_rfl]⟩
  have least := isLeast_csInf inhabited
  constructor
  · intro lt
    by_contra! h
    exact lt.not_ge (least.2 h)
  · intro h
    by_contra! ge
    have low : rows M c (threshold M c k) < k := least.1
    exact (lt_of_le_of_lt (profile_antitone M hc ge) low).not_ge h

/-- A milestone retains every value below β, and has a strictly smaller
value at β. Coefficients further up are controlled only by antitonicity. -/
structure Drop (M : HeightModel) (next old : Column) (β : Ordinal) : Prop where
  before : ∀ a < β, rows M next a = rows M old a
  atRow : rows M next β < rows M old β

private theorem higher_same {M : HeightModel} {c b : Column} {β : Ordinal}
    (hc : StoredColumn M c.entries) (hb : StoredColumn M b.entries)
    (drop : Drop M c b β) {k : Nat} (high : rows M b β < k) :
    threshold M c k = threshold M b k := by
  have hk : 0 < k := Nat.zero_le _ |>.trans_lt high
  apply eq_of_forall_lt_iff
  intro t
  rw [threshold_spec hc hk,threshold_spec hb hk]
  by_cases ht : t < β
  · rw [drop.before t ht]
  · have oldLt := (profile_antitone M hb (le_of_not_gt ht)).trans_lt high
    have newLt := (profile_antitone M hc (le_of_not_gt ht)).trans_lt (drop.atRow.trans high)
    simp [oldLt.not_ge,newLt.not_ge]

private theorem threshold_falls {M : HeightModel} {c b : Column} {β : Ordinal}
    (hc : StoredColumn M c.entries) (hb : StoredColumn M b.entries) (drop : Drop M c b β) :
    threshold M c (rows M b β) < threshold M b (rows M b β) := by
  have hp : 0 < rows M b β := (Nat.zero_le _).trans_lt drop.atRow
  have hn : threshold M c (rows M b β) ≤ β :=
    not_lt.mp (fun h => drop.atRow.not_ge ((threshold_spec hc hp β).mp h))
  exact hn.trans_lt ((threshold_spec hb hp β).mpr le_rfl)

private def Tuple : Nat → Type 1
  | 0 => PUnit
  | d+1 => Ordinal × Tuple d

private def Earlier : (d : Nat) → Tuple d → Tuple d → Prop
  | 0 => fun _ _ => False
  | d+1 => Prod.Lex (· < ·) (Earlier d)

private theorem earlier_wf (d : Nat) : WellFounded (Earlier d) := by
  induction d with
  | zero => exact ⟨fun _ => .intro _ (fun _ hf => hf.elim)⟩
  | succ d ih => exact Ordinal.lt_wf.prod_lex ih

private def tuple (f : Nat → Ordinal) : (d : Nat) → Tuple d
  | 0 => .unit
  | d+1 => (f (d+1),tuple f d)

private theorem tuple_lt {f g : Nat → Ordinal} {i d : Nat} (ip : 0 < i) (bound : i ≤ d)
    (same : ∀ k, i < k → k ≤ d → f k = g k) (less : f i < g i) :
    Earlier d (tuple f d) (tuple g d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases bound.lt_or_eq with hi | rfl
    · apply Prod.lex_def.mpr
      exact Or.inr ⟨same (d+1) hi le_rfl,ih (by omega) (fun k h l => same k h (by omega))⟩
    · exact Prod.Lex.left _ _ less

private theorem drop_tuple {M : HeightModel} {c b : Column} {β : Ordinal} {d : Nat}
    (hc : StoredColumn M c.entries) (hb : StoredColumn M b.entries)
    (bound : rows M b 0 ≤ d) (drop : Drop M c b β) :
    Earlier d (tuple (threshold M c) d) (tuple (threshold M b) d) :=
  tuple_lt ((Nat.zero_le _).trans_lt drop.atRow)
    ((profile_antitone M hb (show 0 ≤ β from zero_le)).trans bound)
    (fun _ hi _ => higher_same hc hb drop hi) (threshold_falls hc hb drop)

/-- If the larger reachable column and target agree below the target support
and each local step has the stated first drop at or above that floor, the
literal target is reached after finitely many actual native steps. -/
theorem reachable_floor (M : HeightModel) (W : Expr) (D : Column → Prop)
    (positive : ∀ h, M.admits h → 0 < M.height h)
    (stored : ∀ c, D c → StoredColumn M c.entries)
    (target : Column) (ht : D target)
    (η : Ordinal) (endTarget : threshold M target 1 = η)
    (step : ∀ q, D q → η < threshold M q 1 →
      ∃ c β, D c ∧ TransGen FiniteStep (W.snoc c) (W.snoc q) ∧ η ≤ β ∧ Drop M c q β)
    (start : Column) (hs : D start) (initial : ∀ t < η, rows M start t = rows M target t) :
    ReflTransGen FiniteStep (W.snoc target) (W.snoc start) := by
  let d := rows M start 0
  have go (v : Tuple d) : ∀ q, D q → rows M q 0 ≤ d → tuple (threshold M q) d = v →
      (∀ t < η, rows M q t = rows M target t) →
      ReflTransGen FiniteStep (W.snoc target) (W.snoc q) := by
    induction v using (earlier_wf d).induction with
    | h v ih =>
      intro q hq bounded he agree
      by_cases more : η < threshold M q 1
      · obtain ⟨c,β,hc,path,after,drop⟩ := step q hq more
        have newBound : rows M c 0 ≤ d := by
          by_cases hβ : β = 0
          · subst β
            exact drop.atRow.le.trans bounded
          · rw [drop.before 0 (pos_iff_ne_zero.mpr hβ)]
            exact bounded
        exact (ih _ (he ▸ drop_tuple (stored _ hc) (stored _ hq) bounded drop) c hc newBound rfl
          (fun t lt => (drop.before t (lt.trans_le after)).trans (agree t lt))).trans path.to_reflTransGen
      · have eq := column_eq_of_profiles M positive q target (stored q hq) (stored target ht) (by
          intro t
          by_cases lt : t < η
          · exact agree t lt
          · have a : rows M q t = 0 := Nat.eq_zero_of_not_pos (fun pos =>
              lt (((threshold_spec (stored _ hq) (by decide : 0 < 1) t).mpr pos).trans_le (le_of_not_gt more)))
            have b : rows M target t = 0 := Nat.eq_zero_of_not_pos (fun pos =>
              lt (endTarget ▸ (threshold_spec (stored _ ht) (by decide : 0 < 1) t).mpr pos))
            exact a.trans b.symm)
        subst q
        exact .refl
  exact go _ start hs le_rfl rfl initial

end
end TBMS.Floor

