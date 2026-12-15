import OneYTruth.BareGap.Ledger

/-! Finite local certificates for the geometric replay. The data of a board are numerical. The prices are an external finite family. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


structure Board (N : Type) (r : ℕ) where
  width : N → N
  mark : N → Prop
  edge : N → Fin r → N → N → N → Prop
  work : N → N → N → Prop

namespace Board

variable (B : Board N r)

def Shape (z : N) := ∀ i a x y, B.edge z i a x y → a ≤ x ∧ x < y ∧ y < B.width z

def Init (m z : N) := B.mark z ∧ B.width z = m ∧ B.Shape z

def Drop (z t : N) :=
  B.mark t ∧ B.width t < B.width z ∧
    ∀ i a x y, B.edge t i a x y → B.edge z i a x y

/-- The copied left part is read from the common response. A genuinely
new seam uses one endpoint template and at most one old outgoing edge. -/
def Source (d : ℕ) (z : N) (k : Fin r) (b c u : N) (f : N → N)
    (i : Fin r) (a x y : N) :=
  (y < u ∧ B.edge z i a x y) ∨
  (∃ q h j, B.edge z i q h j ∧ x = f h ∧ y = f j ∧ a ≤ f q) ∨
  (B.edge z i a x u ∧ Cheap d i a k b ∧
    (y = f c ∨ ∃ q j, B.edge z i q c j ∧ y = f j ∧ a ≤ f q))

/-- An increasing injection identifies the old positions in the new
array. Above u it covers the whole new suffix. -/
structure Copy (d : ℕ) (z t : N) (k : Fin r) (b c u : N) (f : N → N) : Prop where
  paid : B.edge z k b c u
  stays : B.mark t
  slot : ∀ x, x < B.width z → f x < B.width t
  strict : ∀ x y, x < y → y < B.width z → f x < f y
  pin : ∀ x, x < c → f x = x
  cut : f c = u
  onto : ∀ y, u ≤ y → y < B.width t → ∃ j, c ≤ j ∧ j < B.width z ∧ f j = y
  recover : ∀ i a x y, B.edge t i a x y → B.Source d z k b c u f i a x y

def Fire (M : Geo.Model N) (d : ℕ) (z t : N) :=
  ∃ k b c u w, B.Copy d z t k b c u (M.atIndex w)

structure Rules (M : Geo.Model N) (d : ℕ) (step : N → N → Prop) : Prop where
  shape : ∀ z, B.mark z → B.Shape z
  beginRun : ∀ z t, B.mark z → step z t → ∃ h, B.work z t h
  done : ∀ z t, B.mark z → B.work z t 0 → B.Drop z t
  advance : ∀ z t h, B.mark z → B.work z t (M.S h) →
    ∃ w, B.Fire M d z w ∧ B.work w t h

structure Internal (M : Geo.Model N) : Prop where
  width : Fn M B.width
  mark : Ad M B.mark
  edge : ∀ i, ∀ {z a x y}, Fn M z → Fn M a → Fn M x → Fn M y →
    Ad M (fun j => B.edge (z j) i (a j) (x j) (y j))
  work : ∀ {z t h}, Fn M z → Fn M t → Fn M h →
    Ad M (fun j => B.work (z j) (t j) (h j))

variable {B} {W : Ledger M d (r+1)}

structure Draw (B : Board N r) (W : Ledger M d (r+1)) (z v : N) : Prop where
  live : B.mark z
  order : Inc M W.L (B.width z) v
  atom : ∀ ⦃i a x y⦄, B.edge z i a x y →
    W.R i.castSucc (M.atIndex v a) (M.atIndex v x) (M.atIndex v y)

theorem Draw.low {z v x y : N} (w : B.Draw W z v) (l : x ≤ y) (b : y < B.width z) :
    M.atIndex v x = M.atIndex v y ∨ W.L (M.atIndex v x) (M.atIndex v y) :=
  l.eq_or_lt.imp (congrArg _) (fun h => w.order h b)

end Board

end OneY.PairPTO.ACA.Geo.Mixed
