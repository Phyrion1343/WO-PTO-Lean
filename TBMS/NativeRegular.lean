import TBMS.NativePaths
import TBMS.NativeTotality

namespace TBMS.Native

/- A syntactic domain for definedness: all coefficients are positive and
every nonempty expression, including every stored height, starts at zero. -/
mutual
  def Expr.Regular : Expr → Prop
    | .nil => True
    | .snoc p c => p.Regular ∧ (p = .nil → c = .nil) ∧ c.Regular
  def Column.Regular : Column → Prop
    | .nil => True
    | .snoc c v h => c.Regular ∧ 0 < v ∧ h.Regular
end

theorem Column.Regular.entry {c : Column} (hc : c.Regular) {e : Entry} (he : e ∈ c.entries) :
    0 < e.1 ∧ e.2.Regular := by
  cases c with
  | nil => simp [entries] at he
  | snoc c v h =>
    rcases List.mem_append.mp he with old | new
    · exact Column.Regular.entry hc.1 old
    · simpa using List.mem_singleton.mp new ▸ hc.2

theorem Expr.Regular.column {x : Expr} (hx : x.Regular) {c : Column} (hc : c ∈ x.columns) :
    c.Regular := by
  cases x with
  | nil => simp [columns] at hc
  | snoc p d =>
    rcases List.mem_append.mp hc with old | new
    · exact Expr.Regular.column hx.1 old
    · simpa using List.mem_singleton.mp new ▸ hx.2.2

theorem Expr.Regular.positive {x : Expr} (hx : x.Regular) : PositiveColumns x.columns :=
  fun _ hc _ he => ((hx.column hc).entry he).1

theorem Expr.Regular.zero {x : Expr} (hx : x.Regular) (ne : x ≠ .nil) :
    ∃ z : Nat, x.columns[z]? = some Column.nil := by
  cases x with
  | nil => contradiction
  | snoc p c =>
    by_cases h : p = .nil
    · obtain rfl := hx.2.1 h
      subst p; exact ⟨0, rfl⟩
    · obtain ⟨z, hz⟩ := Expr.Regular.zero hx.1 h
      have zl := (List.getElem?_eq_some_iff.mp hz).1
      exact ⟨z, by simpa [columns, List.getElem?_append, zl] using hz⟩

/-- The original API is defined at every index on regular syntax. -/
theorem fs_defined (a : Expr) (ha : a.Regular) (i : Nat) : ∃ b, fs a i = some b := by
  cases a with
  | nil => exact ⟨_, rfl⟩
  | snoc p c =>
    cases c with
    | nil => exact ⟨_, rfl⟩
    | snoc c v h =>
      rw [fs]
      split
      · exact expandSuccessor_defined p _ (by simp [Column.entries]) ha.positive
          (ha.1.zero (fun he => Column.noConfusion (ha.2.1 he))) i
      · obtain ⟨b, hb⟩ := fs_defined h ha.2.2.2.2 i
        exact ⟨_, congrArg (Option.map (replaceHeight p c v)) hb⟩

private theorem componentsRev_nonempty {p : Expr} (hp : p ≠ .nil) : p.componentsRev ≠ [] := by
  cases p with
  | nil => contradiction
  | snoc p c =>
    cases c with
    | nil => simp [Expr.componentsRev]
    | snoc c v h => cases hp : p.componentsRev <;> simp [Expr.componentsRev, hp]

private theorem componentsRev_regular (x : Expr) (hx : x.Regular) :
    ∀ s ∈ x.componentsRev, (s.1.snoc s.2).Regular := by
  cases x with
  | nil => simp [Expr.componentsRev]
  | snoc p c =>
    have ih := componentsRev_regular p hx.1
    cases c with
    | nil =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ⟨trivial, fun _ => rfl, trivial⟩
      · exact ih _ h
    | snoc c v h =>
      have pne : p ≠ .nil := fun he => Column.noConfusion (hx.2.1 he)
      cases hp : p.componentsRev with
      | nil => exact False.elim (componentsRev_nonempty pne hp)
      | cons s ss =>
        rcases s with ⟨q,d⟩
        intro s hs
        simp only [Expr.componentsRev, hp, List.mem_cons] at hs
        rcases hs with rfl | hold
        · exact ⟨ih (q,d) (by simp [hp]), by simp, hx.2.2⟩
        · exact ih s (by simp [hp, hold])

theorem toVertical_regular (x : Expr) (hx : x.Regular) {s : Expr} (hs : s ∈ toVertical x) :
    s.Regular := by
  obtain ⟨⟨p,c⟩, hp, rfl⟩ := List.mem_map.mp hs
  exact componentsRev_regular x hx (p,c) (List.mem_reverse.mp hp)

private theorem foldHeights_regular (c : Column) (hc : c.Regular) (v : Nat) (hv : 0 < v)
    (hs : List Expr) (hh : ∀ h ∈ hs, h.Regular) :
    (hs.foldl (fun acc h => acc.snoc v h) c).Regular := by
  induction hs generalizing c with
  | nil => exact hc
  | cons h hs ih =>
    exact ih (c.snoc v h) ⟨hc, hv, hh h (by simp)⟩ (fun t ht => hh t (by simp [ht]))

theorem replaceHeight_regular {p : Expr} {c : Column} {v : Nat} {h d : Expr}
    (ha : (p.snoc (c.snoc v h)).Regular) (hd : d.Regular) : (replaceHeight p c v d).Regular :=
  ⟨ha.1, fun he => Column.noConfusion (ha.2.1 he),
    foldHeights_regular c ha.2.2.1 v ha.2.2.2.1 _ (fun _ hs => toVertical_regular d hd hs)⟩

theorem fs_zero_regular (a : Expr) (ha : a.Regular) {b : Expr} (hb : fs a 0 = some b) :
    b.Regular := by
  cases a with
  | nil =>
    obtain rfl : Expr.nil = b := Option.some.inj hb
    trivial
  | snoc p c =>
    cases c with
    | nil =>
      obtain rfl : p = b := Option.some.inj hb
      exact ha.1
    | snoc c v h =>
      rw [fs] at hb
      split at hb
      · obtain rfl := expandSuccessor_zero_eq hb
        exact ha.1
      · cases he : fs h 0 with
        | none => simp [he] at hb
        | some d =>
          obtain rfl : replaceHeight p c v d = b := by simpa [he] using hb
          exact replaceHeight_regular ha (fs_zero_regular h ha.2.2.2.2 he)

theorem regular_progress (a : Expr) (ha : a.Regular) (_ : a ≠ .nil) :
    ∃ b, fs a 0 = some b ∧ b.Regular := by
  obtain ⟨b, hb⟩ := fs_defined a ha 0
  exact ⟨b, hb, fs_zero_regular a ha hb⟩

theorem successor_children_nested_regular {p : Expr} {c : Column} {i j : Nat} (hij : i ≤ j)
    {a b : Expr} (ha : expandSuccessor p c i = some a) (hb : expandSuccessor p c j = some b)
    (hm : b.Regular) : Relation.ReflTransGen Step (.finite a) (.finite b) :=
  successor_children_nested Expr.Regular regular_progress hij ha hb hm

end TBMS.Native
