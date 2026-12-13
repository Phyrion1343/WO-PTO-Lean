import TBMS.Bands
import TBMS.BandsCoordinates

/-! Interpretation of the source's search for the first ascension cutoff,
using BMS parent cells on a finite labelled partition. -/
namespace TBMS.Bands

open TBMS.Native YesMetaZFC.BMS

/-- Only the endpoint words actually present in the finite diagram must
be indexed in its ordered partition. -/
structure EndpointGrid where
  present : Vertical → Prop
  index : Vertical → Nat
  less : ∀ x y, present x → present y → (verticalCmp x y = .lt ↔ index x < index y)

/-- The actual grid for a finite collection of canonical native endpoints.
Its indices count the smaller coordinates occurring in that collection. -/
noncomputable def gridOf (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (endpoints : Finset Vertical) (ok : ∀ v ∈ endpoints, Canonical M v) : EndpointGrid where
  present := (· ∈ endpoints)
  index v := (endpoints.filter (fun z => wordHeight M z < wordHeight M v)).card
  less := by
    intro x y hx hy
    have ord := verticalCmp_spec M positive x y (ok _ hx).1 (ok _ hy).1 (ok _ hx).2 (ok _ hy).2
    have strict : verticalCmp x y = .lt ↔ wordHeight M x < wordHeight M y := by
      cases h : verticalCmp x y <;> simp_all [le_of_lt]
    rw [strict]
    constructor
    · intro lt
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro z hz
        have mem := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨mem.1, mem.2.trans lt⟩
      · intro h
        have mem : x ∈ endpoints.filter (fun z => wordHeight M z < wordHeight M y) :=
          Finset.mem_filter.mpr ⟨hx,lt⟩
        rw [← h] at mem
        exact (lt_irrefl _) (Finset.mem_filter.mp mem).2
    · contrapose!
      intro le
      apply Finset.card_le_card
      intro z hz
      have mem := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨mem.1, mem.2.trans_le le⟩

theorem gridOf_zero (M : HeightModel) (positive : ∀ h, M.admits h → 0 < M.height h)
    (ends : Finset Vertical) (ok : ∀ v ∈ ends, Canonical M v) :
    (gridOf M positive ends ok).index [] = 0 := by simp [gridOf, wordHeight]

/-- Per-entry input to the threshold scan: each native entry parent agrees
with the finite forest on its whole interval. The boundary cell is either
in the rectangular matrix or already beyond the active support. -/
inductive EntryBands (G : EndpointGrid) (matrix : BMSArray) (bad root col : Nat)
    (finish : Vertical) : Vertical → List Vertical → List Addr → Prop
  | endBands {extra} (known : G.present finish)
      (ended : ∀ k, G.index finish ≤ k → ¬ Active matrix bad root k col) :
      EntryBands G matrix bad root col finish finish [] extra
  | next {start top vs p j ps}
      (startKnown : G.present start) (topKnown : G.present top)
      (rise : G.index start < G.index top)
      (edge : ∀ k, G.index start ≤ k → k < G.index top → parent k matrix col = some p)
      (boundary : (∃ v, entry? matrix p (G.index top) = some v) ∨
        ¬ Active matrix bad root (G.index top) col)
      (tail : EntryBands G matrix bad root col finish top vs ps) :
      EntryBands G matrix bad root col finish start (top::vs) ((p,j)::ps)

private theorem active_at_le {m : BMSArray} {b r c i j : Nat} (le : i ≤ j)
    (h : Active m b r j c) : Active m b r i c := by
  rcases le.eq_or_lt with rfl | lt
  · exact h
  · exact active_lower lt h

/-- The first cutoff returned by the original scan separates exactly the
active bands of this column. The induction input consists only of the
already computed cutoffs of earlier physical columns. -/
theorem firstCrossing_spec {G : EndpointGrid} {m : BMSArray} {bad root c : Nat}
    {start finish : Vertical} {vs : List Vertical} {ps : List Addr}
    (internal : root < c) (entries : EntryBands G m bad root c finish start vs ps)
    (thresholds : List (Option Vertical))
    (earlier : ∀ p, root ≤ p → p < c → ∃ cut, thresholds[p]? = some (some cut) ∧
        G.present cut ∧ ∀ k, Active m bad root k p ↔ k < G.index cut) :
    ∃ out, firstCrossing root thresholds start vs ps = some out ∧
      G.present (out.getD finish) ∧ G.index start ≤ G.index (out.getD finish) ∧
      ∀ k, G.index start ≤ k → (Active m bad root k c ↔ k < G.index (out.getD finish)) := by
  induction entries with
  | endBands known ended =>
    exact ⟨none,rfl,known,le_rfl,fun k hk => iff_of_false (ended k hk) (not_lt.mpr hk)⟩
  | @next start top vs p j ps hs ht rise edge boundary _ ih =>
    have first := edge _ le_rfl rise
    by_cases before : p < root
    · refine ⟨some start, by simp [firstCrossing, before], hs, le_rfl, ?_⟩
      intro k hk
      apply iff_of_false _ (not_lt.mpr hk)
      intro a
      have ap := (active_parent_iff internal first).mp (active_at_le hk a)
      rcases ap.2 with eq | anc
      · omega
      · have := isAncestor_lt anc
        omega
    · obtain ⟨cut, hcut, hknown, act⟩ := earlier p (Nat.le_of_not_gt before) (parent_some_lt first)
      by_cases begins : verticalCmp start cut = .lt
      · have lo := (G.less _ _ hs hknown).mp begins
        by_cases passes : verticalCmp top cut = .lt
        · have beyond := (G.less _ _ ht hknown).mp passes
          obtain ⟨out, ho, ok, bound, same⟩ := ih
          refine ⟨out, by simpa [firstCrossing, before, hcut, begins, passes] using ho, ok,
            rise.le.trans bound, ?_⟩
          intro k hk
          by_cases old : k < G.index top
          · exact iff_of_true ((active_parent_iff internal (edge k hk old)).mpr
              ((act k).mpr (old.trans beyond))) (old.trans_le bound)
          · exact same k (le_of_not_gt old)
        · have upper : G.index cut ≤ G.index top := Nat.le_of_not_gt (fun lt =>
              passes ((G.less _ _ ht hknown).mpr lt))
          have stop : ¬ Active m bad root (G.index cut) c := by
            rcases upper.eq_or_lt with eq | lt
            · rw [eq]
              rcases boundary with defined | inactive
              · have prev : G.index top - 1 + 1 = G.index top := by omega
                intro a
                have d : ∃ v, entry? m p (G.index top-1+1) = some v := prev ▸ defined
                have u : Active m bad root (G.index top-1+1) c := prev ▸ a
                have parentActive := active_parent_at_boundary internal
                  (edge (G.index top-1) (by omega) (by omega)) d u
                have := (act _).mp parentActive
                omega
              · exact inactive
            · exact fun a => (Nat.lt_irrefl _) ((act _).mp ((active_parent_iff internal
                (edge _ lo.le lt)).mp a))
          refine ⟨some cut, by simp [firstCrossing, before, hcut, begins, passes],
            hknown, lo.le, ?_⟩
          intro k hk
          by_cases live : k < G.index cut
          · exact iff_of_true ((active_parent_iff internal (edge _ hk (live.trans_le upper))).mpr
                ((act _).mpr live)) live
          · exact iff_of_false (fun a => stop (active_at_le (le_of_not_gt live) a)) live
      · have no : ¬ G.index start < G.index cut := fun h => begins ((G.less _ _ hs hknown).mpr h)
        refine ⟨some start, by simp [firstCrossing, before, hcut, begins],
          hs, le_rfl, ?_⟩
        intro k hk
        exact iff_of_false (fun a => no ((act _).mp ((active_parent_iff internal first).mp
          (active_at_le hk a)))) (not_lt.mpr hk)

/-- All columns of a successor copy are processed by the actual native
outer loop. In the suffix strictly after the root, every column is live
at its bottom and therefore has a final endpoint. -/
theorem ascensionThreshold_spec (G : EndpointGrid) (m : BMSArray) (root : Nat) (bad : Vertical)
    (zeroKnown : G.present []) (zero : G.index [] = 0) (badKnown : G.present bad)
    (vs : List (List Vertical)) (ps : List (List Addr))
    (columns : ∀ c, root < c → c < vs.length →
      ∃ finish, (vs[c]?.getD []).getLast? = some finish ∧
        EntryBands G m (G.index bad) root c finish [] (vs[c]?.getD []) (ps[c]?.getD [])) :
    ∃ out, ascensionThreshold vs ps root bad = some out ∧ out.length = vs.length ∧
      ∀ i < vs.length, ∃ cut, out[i]? = some (some cut) ∧ G.present cut ∧
        ∀ k, Active m (G.index bad) root k i ↔ k < G.index cut := by
  suffices gen : ∀ n, n ≤ vs.length → ∃ out, thresholdRows vs ps root bad n = some out ∧
      out.length = n ∧ ∀ i < n, ∃ cut, out[i]? = some (some cut) ∧ G.present cut ∧
        ∀ k, Active m (G.index bad) root k i ↔ k < G.index cut from
    gen vs.length le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    intro bound
    obtain ⟨out, hrows, len, earlier⟩ := ih (by omega)
    have row : ∃ cut, thresholdRow root n bad out (vs[n]?.getD []) (ps[n]?.getD []) = some (some cut) ∧
        G.present cut ∧ ∀ k, Active m (G.index bad) root k n ↔ k < G.index cut := by
      rcases lt_trichotomy n root with left | rfl | right
      · refine ⟨[],by simp [thresholdRow, left],zeroKnown,?_⟩
        intro k
        rw [zero]
        apply iff_of_false _ (Nat.not_lt_zero _)
        rintro ⟨_, same | anc⟩
        · omega
        · have := isAncestor_lt anc
          omega
      · exact ⟨bad, by simp [thresholdRow], badKnown, fun k => by simp [Active]⟩
      · obtain ⟨finish,last,entries⟩ := columns n right (by omega)
        obtain ⟨q,hq,hknown,_,spec⟩ := firstCrossing_spec right entries out (fun p _ hpn => earlier p hpn)
        refine ⟨q.getD finish, ?_, hknown, fun k => spec k (zero ▸ Nat.zero_le k)⟩
        cases q <;> simp [thresholdRow, Nat.not_lt_of_gt right, Nat.ne_of_gt right, hq, last]
    obtain ⟨cut, hrow, ok, spec⟩ := row
    refine ⟨out ++ [some cut], by simp [thresholdRows, hrows, hrow], by simp [len], ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | below
    · exact ⟨cut,by simp [len],ok,spec⟩
    · obtain ⟨old,hget,hold,oldspec⟩ := earlier i below
      exact ⟨old,(List.getElem?_append_left (len ▸ below)).trans hget,hold,oldspec⟩

end TBMS.Bands
