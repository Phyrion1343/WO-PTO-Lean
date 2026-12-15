import OneYTruth.BareGap.Admit

/-! The response interface in the number model. All lists, including the response, use the model's own sequence coding. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


def Cheap (d : ℕ) (i : Fin r) (a : N) (k : Fin r) (b : N) :=
  i < k ∨ i = k ∧ i.val < d ∧ a < b

def Inc (M : Geo.Model N) (L : N → N → Prop) (n v : N) :=
  ∀ ⦃x y⦄, x < y → y < n → L (M.atIndex v x) (M.atIndex v y)

abbrev Edges (N : Type) (r : ℕ) := Fin r → N → N → N → Prop

structure Response (M : Geo.Model N) (d : ℕ) (L : N → N → Prop)
    (R : Edges N r) (k : Fin r) (b c u v w : N) : Prop where
  order : Inc M L u w
  bound : ∀ ⦃i⦄, i < u → L (M.atIndex w i) (M.atIndex v c)
  same : ∀ ⦃i⦄, i < c → M.atIndex w i = M.atIndex v i
  inner : ∀ ⦃i a x y⦄, a ≤ x → x < y → y < u →
    R i (M.atIndex v a) (M.atIndex v x) (M.atIndex v y) →
    R i (M.atIndex w a) (M.atIndex w x) (M.atIndex w y)
  ends : ∀ ⦃i a x⦄, a ≤ x → x < u → Cheap d i a k b →
    R i (M.atIndex v a) (M.atIndex v x) (M.atIndex v u) →
    R i (M.atIndex w a) (M.atIndex w x) (M.atIndex v c)

/-- Static prices ignore the anchor. The one extra price (the star)
is reserved for issuing successive initial labels. -/
structure Ledger (M : Geo.Model N) (d r : ℕ) where
  L : N → N → Prop
  R : Edges N r
  ord_def : Bin M L
  edge_def : ∀ i, ∀ {f g h}, Fn M f → Fn M g → Fn M h →
    Ad M (fun x => R i (f x) (g x) (h x))
  trans : ∀ ⦃x y z⦄, L x y → L y z → L x z
  ti : TI M L
  weaken : ∀ ⦃i : Fin r⦄ ⦃a b x y⦄, (i.val < d → a = b ∨ L a b) → R i b x y → R i a x y
  chain : ∀ ⦃i a x y z⦄, R i a x y → R i a y z → R i a x z
  reply : ∀ ⦃k b c u v⦄, b ≤ c → c < u → Inc M L (M.S u) v →
    R k (M.atIndex v b) (M.atIndex v c) (M.atIndex v u) →
    ∃ w, Response M d L R k b c u v w

structure Start (W : Ledger M d (r+1)) where
  p : N
  E : N
  lt : W.L p E
  init : ∀ i, W.R i p p E

end OneY.PairPTO.ACA.Geo.Mixed
