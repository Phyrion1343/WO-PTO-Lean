import OneYTruth.Gap.CompRules

/-! Additional instructions for the first-order and induction fragments.
The external real names are labels, distinct from the concrete ticket
values. No instruction here converts an arbitrary label to a ticket. -/
namespace OmegaY.PTO.Gap.Comp
open Aux OneY.PairPTO.ACA
variable {K r m : ℕ} {R O W : Type}

/-- The exact arithmetic atoms available without stored permissions. -/
inductive NumAtom (v : Vals R O) : Atom K r m → Prop → Prop where
  | bot : NumAtom v .bot False
  | eq (i j) : NumAtom v (.numEq i j) (v.num i = v.num j)
  | test (t i j) : NumAtom v (.test t i j) (standard t (v.num i) (v.num j))

structure Numeric (D : Data K r m R O W) (P : ℕ → ℕ → Prop) extends Rules D where
  /-- All finite budgets below the ordinary prices are available only
  at an ordinary payment or a branch that chose a finite budget. -/
  finite : ℕ → W → Prop
  start : ∀ {w}, D.pay 0 w → ∀ n, finite n w
  small : ∀ {w i j}, i ≤ j → finite j w → finite i w
  allocate : ∀ {w v n} (d) (p : F K r m), Callable d p → finite (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → finite n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → finite n u → D.has u d (f.act v) p → D.win u) →
    D.win w
  num : ∀ w i, D.name w .num i
  member : ∀ {w d} {v v' : Vals R O} {i j a b}, v.num i = v'.num a → v.real j = v'.real b →
    D.has w d v (.atom (.mem i j)) → D.has w d v' (.atom (.mem a b))
  yes : ∀ {w v a p}, NumAtom v a p → p → D.ok w v → finite 1 w →
    D.has w false v (.atom a) → D.win w
  no : ∀ {w v a p}, NumAtom v a p → ¬p → D.ok w v →
    D.has w true v (.atom a) → D.win w
  outside : R
  ext : ∀ w, D.name w .set outside
  /-- Only allocations actually used by the compiler must preserve
  the external label. -/
  fixed : ∀ {w v n} (d) (p : F K r m), Callable d p → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → f.real outside = outside → D.pay n u →
      D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → f.real outside = outside → D.pay n u →
      D.has u d (f.act v) p → D.win u) →
    D.win w
  ticket : W → ℕ → Prop
  /-- Preservation on both sides of an installation. -/
  save : ∀ {w v n} (d) (p : F K r m), Callable d p → D.pay (n+1) w → D.ok w v →
    (∀ u f, D.Push w u f → f.real outside = outside → (∀ z, ticket w z → ticket u z) →
      D.pay n u → D.demand u d (f.act v) p → D.win u) →
    (∀ u f, D.Push w u f → f.real outside = outside → (∀ z, ticket w z → ticket u z) →
      D.pay n u → D.has u d (f.act v) p → D.win u) →
    D.win w
  readTicket : ∀ {w v i j}, D.ok w v → v.real j = outside →
    D.has w true v (.atom (.mem i j)) → ticket w (v.num i)
  issue : ∀ {w v i j}, D.ok w v → v.real j = outside →
    ticket w (v.num i) → D.pay 0 w → D.has w false v (.atom (.mem i j)) → D.win w
  ask : ∀ {w n x}, ticket w x → D.pay (n+1) w →
    (∀ y, P y x → ∀ u f, D.Push w u f → f.real outside = outside →
      D.pay n u → ticket u y → D.win u) → D.win w

end OmegaY.PTO.Gap.Comp
