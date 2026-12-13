import TBMS.PTO.SplitColumns
import TBMS.PTO.FairDescent

namespace TBMS.PTO.Fair
open Native Bands Geometry Relation Ordinal
noncomputable section

variable {L : Nat → Nat → Prop} [IsWellOrder Nat L] {M : HeightModel}
    {s : Stage L} {x y : Expr} {f : Nat → Nat} {m N t : Nat}

def row (L : Nat → Nat → Prop) [IsWellOrder Nat L] (q : Nat) := 2 + typein L q

structure Table (M : HeightModel) (s : Stage L) (x : Expr) (f : Nat → Nat) : Prop where
  sep : ∀ ⦃i j⦄, i < j → j < s.n → f i + 1 < f j
  short : ∀ ⦃i j a b⦄, i < s.n → j < s.n → a ≤ 1 → b ≤ 1 →
    f i + a < f j + b → PTO.Edge M x 1 (f i + a) (f j + b)
  facts : ∀ ⦃q i j⦄, s.A q i j → PTO.Edge M x (row L q) (f i) (f j)
  pub : ∀ q, PTO.Edge M x (row L q) (f (s.pos 0)) (f (s.pos 1))

structure Marked (M : HeightModel) (s : Stage L) (m : Nat) (x : Expr)
    (f : Nat → Nat) (t : Nat) : Prop extends Table M s x f where
  dom : OuterDomain M x
  mark : m < s.n
  floor : ∀ ⦃i a⦄, i < s.n → a ≤ 1 → PTO.Edge M x 0 (f i + a) t
  high : ∀ ⦃i⦄, i ≤ m → PTO.Edge M x 1 (f i) t

def Ready (M : HeightModel) (s : Stage L) (m : Nat) (x : Expr) : Prop :=
  ∃ f t, Marked M s m x f t ∧ PTO.Edge M x 1 t (t+1)

def Prepared (M : HeightModel) (s : Stage L) (m N : Nat) (x : Expr) : Prop :=
  ∃ f t, Marked M s m x f t ∧ x.columns.length = t+N+2 ∧
    ∀ ⦃a b⦄, t ≤ a → a < b → b < x.columns.length → PTO.Edge M x 0 a b

theorem Table.lt (T : Table M s x f) {i j : Nat} (ij : i < j) (jn : j < s.n) :
    f i < f j := Nat.lt_of_succ_lt (T.sep ij jn)

theorem Marked.bound (T : Marked M s m x f t) {i : Nat} (l : i < s.n) :
    f i + 1 < t := (T.floor l le_rfl).lt

theorem row_lt {a b : Nat} (l : L a b) : row L a < row L b :=
  add_lt_add_right ((typein_lt_typein L).mpr l) _

theorem row_one (q : Nat) : 1 < row L q := one_lt_two.trans_le (self_le_add_right _ _)

end
end TBMS.PTO.Fair
