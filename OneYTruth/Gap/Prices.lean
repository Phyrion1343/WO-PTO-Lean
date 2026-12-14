import OneYTruth.Gap.Anchors

/-!
# Computing prices for calls (§§3.2, 4.1 and 5.2)

Only logical shape and the variables read by stage expressions affect a
price. A predicate denotes a past query when its index is the current one.
A bound ordinal variable can receive any value, including a value much
later than the current hidden stage. No positivity hypothesis is used.
-/
namespace OmegaY.PTO.Gap.Prices
open OmegaY.Keys Anchors

universe u v w
variable {K r m D : ℕ} {X : Type u} [LinearOrder X] {p : X}
    {O : Type v} [LinearOrder O] {U : Type w}

/-- Formula shapes retain actual variable slots, such as NRef O.
All three universal binders have the same scheduling rule. -/
inductive Form (K r : ℕ) (U : Type w) where
  | atom
  | pred (i : Fin r) (stage : Fin (K+1) → U)
  | imp (left right : Form K r U)
  | univ (body : Form K r U)

def Form.depth : Form K r U → ℕ
  | .atom | .pred _ _ => 0
  | .imp a b => max a.depth b.depth + 1
  | .univ a => a.depth + 1

/-- The body of a recursive definition carries its ambient stage even
on a connective with no occurrence of its stage variables. -/
inductive Mode (K r : ℕ) (O : Type v) [LinearOrder O] where
  | ordinary
  | body (i : Fin r) (t : Fin (K+1) → O) (legal : Monotone t)

def Mode.allowed (M : Mode K r O) (i : Fin r) (u : Fin (K+1) → O) : Prop :=
  Monotone u ∧ match M with
  | .ordinary => True
  | .body j t _ => i < j ∨ i = j ∧ toLex u < toLex t

abbrev Price (K : ℕ) (X : Type u) := Lex (ℕ × Key (K+1) X)

theorem earlier {a b : Price K X} :
    a < b ↔ Earlier (ofLex a).1 (ofLex a).2 (ofLex b).1 (ofLex b).2 :=
  Prod.Lex.lt_iff

def width (D : ℕ) : ℕ := 4 * (D+1) + 1

structure Grid (K r D m : ℕ) (O : Type v) [LinearOrder O] (X : Type u)
    [LinearOrder X] (p : X) where
  anchors : Frame X p m
  pack : OBlock.Packing (width D) O X

namespace Grid
variable (G : Grid K r D m O X p)

def fixed (j d : ℕ) : Price K X :=
  toLex (j,G.anchors.key K (toLex (Sum.inl d)))

def index (D d : ℕ) : Fin (width D+1) :=
  ⟨min d (width D),Nat.lt_succ_of_le (min_le_right _ _)⟩

def dyn (i : Fin r) (t : Fin (K+1) → O) (d : ℕ) : Price K X :=
  toLex (i.val+1,G.pack.slot t (index D d))

/-- At every available depth a continuation gets a distinct successor
slot. The final pair above all body slots is reserved for J and K(J). -/
def tick (c : Bool) : ℕ := if c then 1 else 0

theorem tick_le (c : Bool) : tick c ≤ 1 := by cases c <;> decide

def compound (M : Mode K r O) (d : ℕ) (c : Bool) : Price K X :=
  match M with
  | .ordinary => G.fixed (r+1) (4*d+tick c)
  | .body i t _ => G.dyn i t (4*d+tick c)

def symbol (i : Fin r) (t : Fin (K+1) → O) (c : Bool) : Price K X :=
  G.dyn i t (4*(D+1)+tick c)

open scoped Classical in
noncomputable def query (M : Mode K r O) (i : Fin r) (u : Fin (K+1) → O) (c : Bool) : Price K X :=
  if M.allowed i u then G.symbol i u c else G.fixed 0 (tick c)

noncomputable def price (M : Mode K r O) (ρ : U → O) (F : Form K r U) (c : Bool) : Price K X :=
  match F with
  | .atom => G.fixed 0 (tick c)
  | .pred i u => G.query M i (ρ ∘ u) c
  | .imp a b => G.compound M (max a.depth b.depth+1) c
  | .univ a => G.compound M (a.depth+1) c

/-- Chosen using the syntax alone and hence before n or a is supplied. -/
def guard (F : Form K r U) : Price K X := G.fixed (r+1) (4*F.depth+2)

theorem fixed_lt {a b : ℕ} (i : ℕ) (l : a < b) : G.fixed i a < G.fixed i b :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,G.anchors.strict K (Sum.Lex.inl l)⟩)

theorem dyn_lt (i : Fin r) (t : Fin (K+1) → O) {a b : ℕ}
    (l : a < b) (fit : b ≤ width D) : G.dyn i t a < G.dyn i t b := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨rfl,G.pack.slot_strict t ?_⟩
  change min a (width D) < min b (width D)
  omega

theorem atom_lt (M : Mode K r O) (a b : ℕ) :
    G.fixed 0 a < G.compound M b false := by
  cases M <;> exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ _))

theorem previous (j : Fin r) (t : Fin (K+1) → O) (h : Monotone t)
    (i : Fin r) (u : Fin (K+1) → O) (c : Bool) (d : ℕ) :
    G.query (.body j t h) i u c < G.dyn j t d := by
  unfold query
  split
  next yes =>
    rcases yes.2 with l|⟨eq,l⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.succ_lt_succ l))
    · subst i
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,G.pack.slot_earlier l _ _⟩)
  next => exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ _))

theorem ordinary_query (i : Fin r) (u : Fin (K+1) → O) (c : Bool) (d : ℕ) :
    G.query .ordinary i u c < G.fixed (r+1) d := by
  unfold query
  split
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.succ_lt_succ i.isLt))
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ _))

theorem compound_lt (M : Mode K r O) {a b : ℕ} (l : a < b)
    (bd : b ≤ D+1) (c : Bool) :
    G.compound M a c < G.compound M b false := by
  have x := tick_le c
  have e : tick false = 0 := rfl
  cases M with
  | ordinary => exact G.fixed_lt _ (by omega)
  | body i t _ => exact G.dyn_lt i t (by omega) (by unfold width; omega)

theorem below (M : Mode K r O) (ρ : U → O) (F : Form K r U) (c : Bool)
    {d : ℕ} (lt : F.depth < d) (bd : d ≤ D+1) :
    G.price M ρ F c < G.compound M d false := by
  cases F with
  | atom => exact G.atom_lt M _ _
  | pred i u =>
    cases M with
    | ordinary => exact G.ordinary_query _ _ _ _
    | body j t h => exact G.previous j t h _ _ _ _
  | imp a b => exact G.compound_lt M lt bd c
  | univ a => exact G.compound_lt M lt bd c

theorem cont (M : Mode K r O) (ρ : U → O) (F : Form K r U) (bd : F.depth ≤ D) :
    G.price M ρ F false < G.price M ρ F true := by
  have stat (i a : ℕ) : G.fixed i (4*a+tick false) < G.fixed i (4*a+tick true) :=
    G.fixed_lt _ (by simp [tick])
  have dynC (i : Fin r) (t : Fin (K+1) → O) (a : ℕ) (ha : a ≤ D+1) :
      G.dyn i t (4*a+tick false) < G.dyn i t (4*a+tick true) :=
    G.dyn_lt _ _ (by simp [tick]) (by simp only [width,tick,if_true]; omega)
  cases F with
  | atom => exact G.fixed_lt _ (by decide)
  | pred i u =>
    simp only [price,query]
    split
    · exact dynC _ _ _ le_rfl
    · exact G.fixed_lt _ (by decide)
  | imp a b =>
    cases M with
    | ordinary => exact stat _ _
    | body i t _ => exact dynC _ _ _ (bd.trans (Nat.le_succ _))
  | univ a =>
    cases M with
    | ordinary => exact stat _ _
    | body i t _ => exact dynC _ _ _ (bd.trans (Nat.le_succ _))

theorem implication (M : Mode K r O) (ρ : U → O) (F H : Form K r U)
    (bd : (Form.imp F H).depth ≤ D) :
    G.price M ρ F false < G.price M ρ (.imp F H) false ∧
    G.price M ρ H true < G.price M ρ (.imp F H) false := by
  have lim := bd.trans (Nat.le_succ _)
  exact ⟨G.below M ρ F false (Nat.lt_succ_of_le (le_max_left _ _)) lim,
     G.below M ρ H true (Nat.lt_succ_of_le (le_max_right _ _)) lim⟩

/-- The instance may use an arbitrarily late freshly bound name.
Price uniformity requires no comparison of the two environments. -/
theorem universal (M : Mode K r O) (ρ σ : U → O) (F : Form K r U)
    (bd : F.depth ≤ D) :
    G.price M σ F true < G.price M ρ (.univ F) false :=
  G.below M σ F true (Nat.lt_succ_self _) (Nat.succ_le_succ bd)

theorem unfold_call (j : Fin r) (t : Fin (K+1) → O) (h : Monotone t)
    (ρ : U → O) (F : Form K r U) (bd : F.depth ≤ D) :
    G.price (.body j t h) ρ F true < G.symbol j t false :=
  G.below (.body j t h) ρ F true (Nat.lt_succ_of_le bd) le_rfl

theorem predicate (M : Mode K r O) (j : Fin r) (u : Fin (K+1) → U)
    (ρ : U → O) (h : M.allowed j (ρ ∘ u))
    (σ : U → O) (F : Form K r U) (bd : F.depth ≤ D) :
    G.price (.body j (ρ ∘ u) h.1) σ F true < G.price M ρ (.pred j u) false := by
  rw [price,query,if_pos h]
  exact G.unfold_call j (ρ ∘ u) h.1 σ F bd

theorem invalid (M : Mode K r O) (j : Fin r) (u : Fin (K+1) → U)
    (ρ : U → O) (h : ¬ M.allowed j (ρ ∘ u)) (c : Bool) :
    G.price M ρ (.pred j u) c = G.price M ρ .atom c := by
  simp only [price,query,if_neg h]

/-- One fixed choice is high enough for both the witness guard and
the registration guard. This holds for all assignments, with no dynamic
depth hypothesis on the public formula. -/
theorem guard_gap (F : Form K r U) (ρ σ : U → O) (c : Bool) :
    G.price .ordinary ρ F c < G.guard F ∧
      G.guard F < G.price .ordinary σ (.imp F .atom) false := by
  constructor
  · have l := tick_le c
    cases F with
    | atom => exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_succ r))
    | pred i u => exact G.ordinary_query i _ _ _
    | imp a b => exact G.fixed_lt _ (by simp only [Form.depth]; omega)
    | univ a => exact G.fixed_lt _ (by simp only [Form.depth]; omega)
  · exact G.fixed_lt _ (by simp only [Form.depth,tick, Bool.false_eq_true,if_false]; omega)

/-- The two low-price obligations in two_cuts, with possibly different
environments at the invocation and witness installation sites. -/
theorem bounding (F : Form K r U) (ρ σ : U → O) :
    let a := G.price .ordinary ρ F false
    let b := G.guard F
    let d := G.price .ordinary σ (.imp F .atom) false
    Earlier (ofLex a).1 (ofLex a).2 (ofLex d).1 (ofLex d).2 ∧
    Earlier (ofLex a).1 (ofLex a).2 (ofLex b).1 (ofLex b).2 := by
  obtain ⟨l,u⟩ := G.guard_gap F ρ σ false
  exact ⟨earlier.mp (l.trans u),earlier.mp l⟩

/-- Both value and continuation prices stay below the allocation bands.
Band zero is for small atoms, bands 1 through r are recursive, and r+1
is for ordinary connectives and registration guards. -/
theorem band (M : Mode K r O) (ρ : U → O) (F : Form K r U) (c : Bool) :
    (ofLex (G.price M ρ F c)).1 < r+2 := by
  have small (i : Fin r) : i.val+1 < r+2 := by omega
  cases F with
  | atom => exact Nat.zero_lt_succ _
  | pred i u =>
    simp only [price,query]
    split
    · exact small i
    · exact Nat.zero_lt_succ _
  | imp | univ =>
    cases M with
    | ordinary => exact Nat.lt_succ_self _
    | body i _ _ => exact small i

variable {x : X}

def Present (x : X) (t : Fin (K+1) → O) : Prop :=
  G.pack.block (t (Fin.last K)) (Fin.last (width D)) ≤ x

theorem fits (M : Mode K r O) (ρ : U → O) (F : Form K r U) (c : Bool)
    (sep : G.anchors.sep < x)
    (hidden : ∀ i t h, M = .body i t h → G.Present x t)
    (args : ∀ i u, F = .pred i u → M.allowed i (ρ ∘ u) → G.Present x (ρ ∘ u)) :
    Fits (ofLex (G.price M ρ F c)).2 x := by
  have fixedOK (i d : ℕ) : Fits (ofLex (G.fixed i d)).2 x := G.anchors.fits _ _ sep
  have comp (d : ℕ) : Fits (ofLex (G.compound M d c)).2 x := by
    cases M with
    | ordinary => exact fixedOK _ _
    | body i t h => exact G.pack.slot_fits t h _ (hidden _ _ _ rfl)
  cases F with
  | atom => exact fixedOK _ _
  | pred i u =>
    simp only [price,query]
    split
    next h => exact G.pack.slot_fits _ h.1 _ (args _ _ rfl h)
    next => exact fixedOK _ _
  | imp | univ => exact comp _

/-- A whole schedule starts on the existing table. -/
theorem start (W : Bands (K+1) (r+4) X) (H : Grid K r D m O X W.p)
    (M : Mode K r O) (ρ : U → O) (F : Form K r U) (c : Bool)
    (hidden : ∀ i t h, M = .body i t h → H.Present W.p t)
    (args : ∀ i u, F = .pred i u → M.allowed i (ρ ∘ u) → H.Present W.p (ρ ∘ u)) :
    W.R (ofLex (H.price M ρ F c)).1 (ofLex (H.price M ρ F c)).2 W.p W.E :=
  W.start ((H.band M ρ F c).trans (by omega)) (H.fits M ρ F c H.anchors.small hidden args)

end Grid

/-! Extract a source-formula shape from NameTy. Internal closure
constructors are rejected here. Their stage and continuation tag are
supplied separately to Grid.price. -/
variable {R A R' A' : Type*}

def Form.map {V : Type*} (f : U → V) : Form K r U → Form K r V
  | .atom => .atom
  | .pred i u => .pred i (f ∘ u)
  | .imp F H => .imp (F.map f) (H.map f)
  | .univ F => .univ (F.map f)

theorem Form.depth_map {V : Type*} (f : U → V) (F : Form K r U) :
    (F.map f).depth = F.depth := by
  induction F <;> simp_all only [Form.depth,Form.map]

def shape (r : ℕ) : NameTy (K+1) R A → Option (Form K r (NRef A))
  | .bot | .arithmetic _ | .external _ | .member _ _ | .ordLt _ _ | .ordEq _ _ => some .atom
  | .predicate i u _ _ _ => if h : i < r then some (.pred ⟨i,h⟩ u) else none
  | .atStage _ _ | .kont _ => none
  | .imp F H => (shape r F).bind (fun f => (shape r H).map (.imp f))
  | .allN F | .allR F | .allO F => (shape r F).map Form.univ

theorem shape_rename (r : ℕ) (f : R → R') (g : A → A') (T : NameTy (K+1) R A) :
    shape r (T.rename f g) = (shape r T).map (Form.map (NRef.map g)) := by
  induction T with
  | predicate i u _ _ _ =>
    simp only [NameTy.rename,shape]
    split <;> rfl
  | imp a b ia ib =>
    simp only [NameTy.rename,shape,ia,ib]
    cases shape r a <;> cases shape r b <;> rfl
  | allN a ih | allR a ih | allO a ih =>
    simp only [NameTy.rename,shape,ih]
    cases shape r a <;> rfl
  | _ => rfl

theorem guard_rename (G : Grid K r D m O X p) (f : R → R') (g : A → A')
    {T : NameTy (K+1) R A} {F : Form K r (NRef A)} (h : shape r T = some F) :
    ∃ H, shape r (T.rename f g) = some H ∧ G.guard H = G.guard F := by
  refine ⟨F.map (NRef.map g),?_,?_⟩
  · rw [shape_rename,h]; rfl
  · simp only [Grid.guard,Form.depth_map]

end OmegaY.PTO.Gap.Prices
#print axioms OmegaY.PTO.Gap.Prices.Grid.below
#print axioms OmegaY.PTO.Gap.Prices.Grid.cont
#print axioms OmegaY.PTO.Gap.Prices.Grid.implication
#print axioms OmegaY.PTO.Gap.Prices.Grid.universal
#print axioms OmegaY.PTO.Gap.Prices.Grid.predicate
#print axioms OmegaY.PTO.Gap.Prices.Grid.bounding
#print axioms OmegaY.PTO.Gap.Prices.Grid.start
#print axioms OmegaY.PTO.Gap.Prices.guard_rename
