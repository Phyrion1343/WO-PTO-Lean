import TBMS.Native

/-! A syntax measure for the **zero-index** original expansion. -/
namespace TBMS.Native

-- Count physical columns recursively. An empty height, which can occur on
-- raw inputs, has weight one when stored in a column and zero when erased.
mutual
  def Expr.mass : Expr → Nat
    | .nil => 0
    | .snoc p c => p.mass + c.mass + 1

  def Column.mass : Column → Nat
    | .nil => 0
    | .snoc c _ h => c.mass + max 1 h.mass
end

private def componentMass (s : Expr × Column) : Nat := (s.1.snoc s.2).mass

private theorem componentsRev_mass (x : Expr) :
    (x.componentsRev.map componentMass).sum = x.mass := by
  cases x with
  | nil => rfl
  | snoc p c =>
    have ih := componentsRev_mass p
    cases c with
    | nil => simp [Expr.componentsRev, componentMass, Expr.mass, Column.mass] at *; omega
    | snoc c v h =>
      simp only [Expr.componentsRev]
      cases he : p.componentsRev with
      | nil =>
        simp [he] at ih
        simp [componentMass, Expr.mass, ih]
      | cons first rest =>
        rcases first with ⟨q, d⟩
        simp [he, componentMass, Expr.mass] at ih ⊢
        omega

theorem toVertical_mass (x : Expr) :
    ((toVertical x).map (fun h => max 1 h.mass)).sum = x.mass := by
  have reduce (s : Expr × Column) : max 1 (s.1.snoc s.2).mass = componentMass s := by
    simp [componentMass, Expr.mass]
  simpa [toVertical, List.map_map, Function.comp_def, reduce] using componentsRev_mass x

private theorem foldHeights_mass (hs : List Expr) (c : Column) (v : Nat) :
    (hs.foldl (fun acc h => acc.snoc v h) c).mass =
      c.mass + (hs.map (fun h => max 1 h.mass)).sum := by
  induction hs generalizing c with
  | nil => simp
  | cons h hs ih =>
    simp [ih, Column.mass, Nat.add_assoc]

theorem replaceHeight_mass (p : Expr) (c : Column) (v : Nat) (x : Expr) :
    (replaceHeight p c v x).mass = p.mass + (c.mass + x.mass) + 1 := by
  simp [replaceHeight, Expr.mass, foldHeights_mass, toVertical_mass]

/-- Every defined index-zero step at a nonempty raw finite expression strictly
decreases the syntax measure. No carrier membership assumption is needed. -/
theorem fs_zero_mass_lt (a : Expr) {b : Expr} (ha : a ≠ .nil) (hab : fs a 0 = some b) :
    b.mass < a.mass := by
  cases a with
  | nil => contradiction
  | snoc p c =>
    cases c with
    | nil =>
      obtain rfl : p = b := Option.some.inj hab
      simp [Expr.mass, Column.mass]
    | snoc c v h =>
      rw [fs] at hab
      split at hab
      · obtain rfl := expandSuccessor_zero_eq hab
        simp only [Expr.mass]; omega
      · cases he : fs h 0 with
        | none => simp [he] at hab
        | some d =>
          obtain rfl : replaceHeight p c v d = b := by simpa [he] using hab
          rw [replaceHeight_mass, Expr.mass, Column.mass]
          by_cases hh : h = .nil
          · subst h
            obtain rfl : Expr.nil = d := Option.some.inj he
            simp [Expr.mass]
          · have ih := fs_zero_mass_lt h hh he
            omega

def ZeroStep (b a : Expr) : Prop := a ≠ .nil ∧ fs a 0 = some b

theorem zeroStep_wellFounded : WellFounded ZeroStep :=
  Subrelation.wf (fun {_b a} h => fs_zero_mass_lt a h.1 h.2) (measure Expr.mass).wf

end TBMS.Native
