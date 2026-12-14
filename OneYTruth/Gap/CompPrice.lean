import OneYTruth.Gap.CompType

/-! Banded prices, with a separate static band for finite budgets
chosen after a natural input. The static bands do not require a bound
on public formula depth. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OmegaY.Keys
open Prices (width)
variable {K r m k D L : ℕ} {X : Type} [LinearOrder X] {f g : X → X}

structure Setup (K r m D : ℕ) (X : Type) [LinearOrder X] where
  W : Bands (K+1) (r+5) X
  strong : Strong W
  A : Anchors.Frame X W.p 0
  sig : Signature K r m
  depth : ∀ i, (sig.body i).shape.depth ≤ D
  space : 20 ≤ D
  P : ℕ → ℕ → Prop

namespace Setup
abbrev State (T : Setup K r m D X) := World (width D) X T.A.sep

variable (T : Setup K r m D X)
def anchor (n : ℕ) := T.A.anchor (toLex (.inl n))
def fixed (j d : ℕ) : Prices.Price K X :=
  toLex (j,Anchors.constant K (T.anchor d))

def ordBudget (d : ℕ) := T.fixed (r+4) d
def numBudget (d : ℕ) := T.fixed (r+3) d
def guard (p : F K r m) := T.fixed (r+1) (4*p.shape.depth+2)

def dyn (w : T.State) (j : ℕ) (t : Aux.Keys K X) (n : ℕ) : Prices.Price K X :=
  toLex (j,toLex fun i => ↑(w.slot (t i)
    (if i = Fin.last K then Prices.Grid.index D n else 0)))

def tick (d : Bool) : ℕ := if d then 0 else 1

def compound (w : T.State) (M : Comp.Mode K r X) (n : ℕ) (d : Bool) :=
  match M with
  | .outer => T.fixed (r+1) (4*n+tick d)
  | .localAt i t => T.dyn w (i.val+1) t (4*n+tick d)

def charge (w : T.State) (d : Bool) : Tag K r m X → Prices.Price K X
  | .query i t _ => T.dyn w (i.val+1) t (4*(D+1)+tick d)
  | .imp M _ p q => T.compound w M (max p.shape.depth q.shape.depth+1) d
  | .all M _ _ _ p => T.compound w M (p.shape.depth+1) d
  | _ => T.fixed 0 (tick d)

def Edge (p : Prices.Price K X) (x y : X) :=
  T.W.R (ofLex p).1 (ofLex p).2 x y

def FitsAt (p : Prices.Price K X) (x : X) := Fits (ofLex p).2 x

def inWorld (w : T.State) (p : Prices.Price K X) :=
  Allocation.Supported (ofLex p).2 w.points

def Pay (w : T.State) (p : Prices.Price K X) :=
  ∃ s, w.Site s ∧ T.Edge p s w.b

variable {T} {w u : T.State} {c x y : X} {p q : Prices.Price K X}

theorem Edge.lt (e : T.Edge p x y) : x < y := (T.W.valid e).2.2
theorem Edge.fit (e : T.Edge p x y) : FitsAt p x := (T.W.valid e).2.1
theorem Edge.later (e : T.Edge p x y) (l : T.Edge p y c) : T.Edge p x c :=
  T.strong.2 e l

theorem Edge.less (e : T.Edge p x y) (l : q < p) (fit : FitsAt q x) : T.Edge q x y :=
  T.strong.1 e (Prices.earlier.mp l) fit

theorem Edge.lower (e : T.Edge p x y) (l : q ≤ p) (fit : FitsAt q x) : T.Edge q x y := by
  rcases l.lt_or_eq with lt|rfl
  · exact e.less lt fit
  exact e

theorem Pay.lower (h : T.Pay w p) (l : q ≤ p)
    (fit : ∀ x, w.Site x → FitsAt q x) : T.Pay w q := by
  obtain ⟨s,a,e⟩ := h
  exact ⟨s,a,e.lower l (fit _ a)⟩

variable (T)
theorem fixed_lt {a b : ℕ} (j) (lt : a < b) : T.fixed j a < T.fixed j b :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,T.A.strict _ (Sum.Lex.inl lt)⟩)

theorem fixed_fit (j d) (h : T.A.sep < x) : FitsAt (T.fixed j d) x :=
  T.A.fits K _ h

theorem fixed_early (j d) {a : Fin (K+1)} {z : X}
    (h : (ofLex (T.fixed j d)).2 a = ↑z) : z < T.A.sep :=
  (WithTop.coe_injective h).symm.trans_lt (T.A.below _)

theorem fixed_lower (j) (h : T.Pay w (T.fixed j k)) (le : L ≤ k) :
    T.Pay w (T.fixed j L) :=
  h.lower ((show StrictMono (T.fixed j) from fun _ _ => T.fixed_lt j).monotone le)
    (fun _ a => T.fixed_fit _ _ a.high)

theorem dyn_lt (w : T.State) (i : ℕ) (t : Aux.Keys K X) (h : Present w w.b t)
    {a b : ℕ} (lt : a < b) (bd : b ≤ width D) :
    T.dyn w i t a < T.dyn w i t b := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨rfl,Fin.last K,?_,?_⟩
  · intro j hj
    simp only [dyn,Pi.toLex_apply,if_neg hj.ne]
  · simp only [dyn,Pi.toLex_apply,if_true,WithTop.coe_lt_coe]
    apply w.inside _ (h _).1
    change min a (width D) < min b (width D)
    omega

theorem band (w : T.State) (d : Bool) (t : Tag K r m X) :
    (ofLex (T.charge w d t)).1 < r+2 := by
  have small (i : Fin r) : i.val+1 < r+2 := by omega
  cases t with
  | query i => exact small i
  | imp M | all M =>
    cases M with
    | outer => exact Nat.lt_succ_self _
    | localAt i => exact small i
  | _ => exact Nat.zero_lt_succ _

theorem public_lt (w : T.State) (d : Bool) (v : Store K r m X) (p : F K r m) :
    T.charge w d (label .outer v p) < T.guard p := by
  have small (a : Atom K r m) :
      (ofLex (T.charge w d (evalAtom .outer v a))).1 < r+1 := by
    have bit (P : Prop) : (ofLex (T.charge w d (Tag.bit P))).1 < r+1 := by
      unfold Tag.bit
      split <;> exact Nat.zero_lt_succ _
    cases a with
    | call j u =>
      rw [evalAtom]
      split
      · exact Nat.succ_lt_succ j.isLt
      · exact Nat.zero_lt_succ _
    | bot | mem => exact Nat.zero_lt_succ _
    | _ => exact bit _
  have t : tick d < 2 := by cases d <;> decide
  cases p with
  | atom a => exact Prod.Lex.lt_iff.mpr (.inl (small a))
  | imp p q | all _ _ p =>
    apply T.fixed_lt
    simp only [F.shape,Prices.Form.depth]
    omega

end Setup
end OmegaY.PTO.Gap.Comp
