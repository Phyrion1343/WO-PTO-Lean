import TBMS.RowCarriers

/-! A generated transfinite bad row. Its copies are computed at every
natural index and with the actual original successor algorithm. -/
namespace TBMS.Native

open Relation TBMS.Bands
open scoped Ordinal

def successorSeedColumn (h : Expr) : Column := (Column.snoc .nil 1 h).snoc 1 one
def successorSeed (h : Expr) : Expr := one.snoc (successorSeedColumn h)

def staircase (h : Expr) : Nat → Expr
  | 0 => one
  | n+1 => (staircase h n).snoc (.snoc .nil (n+1) h)

private def seedData (h : Expr) : SuccessorData :=
  ⟨0, [(1,h), (1,one)], [some [h], some [h]]⟩

private theorem selfCmp (h : Expr) : cmp h h = .eq := (cmp_eq_iff h h).mpr rfl

private theorem seed_data (h : Expr) : successorData one (successorSeedColumn h) = some (seedData h) := by
  simp [successorData, successorSeedColumn, Expr.columns, Column.entries, one, parents, parentRows,
    parentRow, previous, seekParent, before, columnVerticals, verticalAdd, indexAfter,
    columnSub, ascensionThreshold, thresholdRows, thresholdRow, firstCrossing, verticalCmp, lexRun,
    selfCmp, seedData]

private theorem copied_seed (h : Expr) (w : Nat) :
    copiedBlock one (seedData h) w = some [.snoc .nil w h] := by
  simp [copiedBlock, seedData, one, Expr.columns, copyColumn, Column.entries, Column.ofEntries,
    columnAdd, columnTruncate, selfCmp, List.range_succ]

/-- For every height expression h and copy index n, ()(1^h,1) gives the
literal staircase ()(1^h)(2^h)…(n^h). -/
theorem fs_successorSeed (h : Expr) (n : Nat) :
    fs (successorSeed h) n = some (staircase h n) := by
  change expandSuccessor one (successorSeedColumn h) n = _
  rw [expandSuccessor, seed_data]
  change appendBlocks one (seedData h) n = some (staircase h n)
  induction n with
  | zero => rfl
  | succ n ih => simp [appendBlocks, ih, appendBlock, copied_seed, staircase]

private def follow (a : Expr) : List Nat → Option Expr
  | [] => some a
  | n :: ns => if a = .nil then none else fs a n >>= (follow · ns)

private theorem follows_path (a : Expr) (ns : List Nat) {b : Expr} (h : follow a ns = some b) :
    ReflTransGen FiniteStep b a := by
  induction ns generalizing a with
  | nil => obtain rfl := Option.some.inj h; exact .refl
  | cons n ns ih =>
    by_cases zero : a = .nil
    · simp [follow, zero] at h
    · simp only [follow, zero, ↓reduceIte] at h
      cases e : fs a n with
      | none => simp [e] at h
      | some c => exact (ih c (by simpa [e] using h)).tail (.finite _ _ n zero e)

/-- The example with h = ω lies in the actual generated domain. -/
theorem successorSeed_omega_standard : Standard (successorSeed (tower 1)) :=
  standard_iff_tower_path.mpr ⟨3, follows_path (tower 3) [1,2,1,1,0] (by cbv)⟩

/-- Its controlling ordinal row is exactly ω, and every child, for every
finite index, is the corresponding ω-height staircase in the generated domain. -/
theorem omega_row_expansion (n : Nat) :
    wordHeight firstLimitModel (before (columnVerticals (successorSeedColumn (tower 1))) 1) = ω ∧
    fs (successorSeed (tower 1)) n = some (staircase (tower 1) n) ∧
    Standard (staircase (tower 1) n) := by
  refine ⟨?_, fs_successorSeed _ _, ?_⟩
  · change wordHeight firstLimitModel [tower 1] = _
    simp [wordHeight, firstLimitModel, show tower 1 ≠ one by decide]
  · exact TransGen.trans (.single (.finite _ _ n (by rintro ⟨⟩) (fs_successorSeed _ _)))
      successorSeed_omega_standard

end TBMS.Native
