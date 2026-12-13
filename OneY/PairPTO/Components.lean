import Std

/-!
# Threshold components of one layer of a finite reflection table

The vertices and logical prices are zero based. The stored maximum is zero
for an absent edge and `p + 1` for a nonempty edge of price `p`.
Only strict edges count when deciding whether a component needs a ticket.
-/

namespace OneY.PairPTO.Components

structure Laws (n : Nat) (M : Nat → Nat → Nat) : Prop where
  bound : ∀ {a b : Nat}, a < b → b < n → M a b ≤ a + 1
  same : ∀ {a b z : Nat}, a < b → b < z → z < n →
    min (M a b) (M b z) = min (M a z) (M b z)

/-- A threshold path may traverse the edges in either direction. -/
inductive Connected (n : Nat) (M : Nat → Nat → Nat) (p : Nat) : Nat → Nat → Prop
  | refl {x : Nat} : p ≤ x → x < n → Connected n M p x x
  | edge {x y : Nat} : p ≤ x → x < y → y < n → p + 1 ≤ M x y → Connected n M p x y
  | symm {x y : Nat} : Connected n M p x y → Connected n M p y x
  | trans {x y z : Nat} : Connected n M p x y → Connected n M p y z → Connected n M p x z

/-- Directed ancestry at a threshold, including the diagonal. -/
structure Above (n : Nat) (M : Nat → Nat → Nat) (p x y : Nat) : Prop where
  price : p ≤ x
  le : x ≤ y
  valid : y < n
  strict : x < y → p + 1 ≤ M x y

variable {n : Nat} {M : Nat → Nat → Nat} {p q x y z c u : Nat}

theorem Connected.bounds (h : Connected n M p x y) :
    p ≤ x ∧ x < n ∧ p ≤ y ∧ y < n := by
  induction h with
  | refl | edge => omega
  | symm _ ih => omega
  | trans _ _ ih₁ ih₂ => omega

theorem Connected.weaken (h : Connected n M q x y) (hpq : p ≤ q) : Connected n M p x y := by
  induction h with
  | refl _ hn => exact .refl (by omega) hn
  | edge _ hxy hy _ => exact .edge (by omega) hxy hy (by omega)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A meeting point identifies the entire higher component inside the lower one. -/
theorem higher_subset (hpq : p ≤ q) (hx : Connected n M p c x)
    (hy : Connected n M q y x) (hz : Connected n M q y z) :
    Connected n M p c z :=
  hx.trans ((hy.symm.trans hz).weaken hpq)

theorem Above.refl (hp : p ≤ x) (hn : x < n) : Above n M p x x :=
  ⟨hp, Nat.le_refl _, hn, fun h => False.elim (Nat.lt_irrefl _ h)⟩

theorem Above.connected (h : Above n M p x y) : Connected n M p x y := by
  rcases Nat.eq_or_lt_of_le h.le with rfl | hxy
  · exact .refl h.price h.valid
  · exact .edge h.price hxy h.valid (h.strict hxy)

theorem Above.trans (h : Above n M p x y) (g : Above n M p y z) (laws : Laws n M) :
    Above n M p x z := by
  rcases Nat.eq_or_lt_of_le h.le with rfl | hxy
  · exact g
  rcases Nat.eq_or_lt_of_le g.le with rfl | hyz
  · exact h
  refine ⟨h.price, Nat.le_trans h.le g.le, g.valid, fun _ => ?_⟩
  have := laws.same hxy hyz g.valid
  have := h.strict hxy
  have := g.strict hyz
  omega

theorem Above.of_common_target (h : Above n M p x z) (g : Above n M p y z)
    (hxy : x ≤ y) (laws : Laws n M) : Above n M p x y := by
  rcases Nat.eq_or_lt_of_le g.le with rfl | hyz
  · exact h
  refine ⟨h.price, hxy, Nat.lt_trans hyz g.valid, fun hlt => ?_⟩
  have := laws.same hlt hyz g.valid
  have := h.strict (Nat.lt_trans hlt hyz)
  have := g.strict hyz
  omega

/-- Every undirected path can be replaced by two forward edges from one vertex. -/
theorem Connected.common (path : Connected n M p x y) (laws : Laws n M) :
    ∃ a, Above n M p a x ∧ Above n M p a y := by
  induction path with
  | @refl x hp hn => exact ⟨x, .refl hp hn, .refl hp hn⟩
  | @edge x y hp hxy hn he =>
      exact ⟨x, .refl hp (Nat.lt_trans hxy hn), ⟨hp, Nat.le_of_lt hxy, hn, fun _ => he⟩⟩
  | symm _ ih =>
      obtain ⟨a, ax, ay⟩ := ih
      exact ⟨a, ay, ax⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨a, ax, ay⟩ := ih₁
      obtain ⟨b, byEdge, bz⟩ := ih₂
      rcases Nat.le_total a b with hab | hba
      · exact ⟨a, ax, (ay.of_common_target byEdge hab laws).trans bz laws⟩
      · exact ⟨b, (byEdge.of_common_target ay hba laws).trans ax laws, bz⟩

private theorem least_nat {P : Nat → Prop} {x : Nat} (hx : P x) :
    ∃ m, P m ∧ ∀ z, P z → m ≤ z := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      by_cases smaller : ∃ y, y < x ∧ P y
      · obtain ⟨y, hy, h⟩ := smaller
        exact ih y hy h
      · exact ⟨x, hx, fun z hz => Nat.le_of_not_gt (fun lt => smaller ⟨z, lt, hz⟩)⟩

theorem first_reaches (laws : Laws n M) (hp : p ≤ c) (hc : c < n) :
    ∃ a, Connected n M p c a ∧ ∀ x, Connected n M p c x → Above n M p a x := by
  obtain ⟨a, ha, first⟩ := least_nat (P := Connected n M p c) (.refl hp hc)
  refine ⟨a, ha, fun x hx => ?_⟩
  obtain ⟨b, ba, bx⟩ := (ha.symm.trans hx).common laws
  have ab := first b (ha.trans ba.connected.symm)
  have eq := Nat.le_antisymm ab ba.le
  exact eq.symm ▸ bx

/-- The edge must be strict and its maximum must equal the named price. -/
def Ticket (n : Nat) (M : Nat → Nat → Nat) (p c : Nat) : Prop :=
  ∃ x y, Connected n M p c x ∧ x < y ∧ y < n ∧ M x y = p + 1

theorem Ticket.move (t : Ticket n M p c) (h : Connected n M p c x) : Ticket n M p x := by
  obtain ⟨a, b, ca, hab, hb, e⟩ := t
  exact ⟨a, b, h.symm.trans ca, hab, hb, e⟩

theorem Ticket.bounds (t : Ticket n M p c) : p ≤ c ∧ c < n := by
  obtain ⟨_, _, h, _⟩ := t
  exact ⟨h.bounds.1, h.bounds.2.1⟩

theorem edge_ticket (laws : Laws n M) (hxy : x < y) (hy : y < n)
    (h : M x y = p + 1) : Ticket n M p x ∧ Ticket n M p y := by
  have hb := laws.bound hxy hy
  have px : p ≤ x := by omega
  have t : Ticket n M p x := ⟨x, y, .refl px (by omega), hxy, hy, h⟩
  exact ⟨t, t.move (.edge px hxy hy (by omega))⟩

/-- A price realised as the maximum of a strict edge in the threshold component. -/
def Realised (n : Nat) (M : Nat → Nat → Nat) (p c q : Nat) : Prop :=
  p ≤ q ∧ ∃ x y, Connected n M p c x ∧ x < y ∧ y < n ∧ M x y = q + 1

theorem Realised.of_edge (hc : Connected n M p c x) (hxy : x < y) (hy : y < n)
    (h : p + 1 ≤ M x y) : Realised n M p c (M x y - 1) :=
  ⟨by omega, x, y, hc, hxy, hy, by omega⟩

/-- Raising the threshold to a lower bound for all strict edges only risks
losing an isolated vertex. -/
theorem Connected.raise_or_eq (path : Connected n M p x y) (laws : Laws n M)
    (lower : ∀ r, Realised n M p c r → q ≤ r) (cx : Connected n M p c x) :
    x = y ∨ Connected n M q x y := by
  induction path with
  | refl => exact Or.inl rfl
  | @edge a b _ hab hb he =>
      have hq := lower _ (Realised.of_edge cx hab hb he)
      have hbnd := laws.bound hab hb
      exact Or.inr (.edge (by omega) hab hb (by omega))
  | symm path ih =>
      rcases ih (cx.trans path.symm) with eq | sub
      · exact Or.inl eq.symm
      · exact Or.inr sub.symm
  | trans line _ ih₁ ih₂ =>
      have last := ih₂ (cx.trans line)
      rcases ih₁ cx with rfl | first
      · exact last
      rcases last with rfl | second
      · exact Or.inr first
      · exact Or.inr (first.trans second)

/-- The parent chosen for an absent predecessor ticket at cut c, upper end u.
In these zero-based names the control is p + 1. -/
structure Parent (n : Nat) (M : Nat → Nat → Nat) (p c u q : Nat) : Prop where
  greater : p < q
  upper : q + 1 ≤ M c u
  ticket : Ticket n M q c
  least : ∀ r, Realised n M p c r → q ≤ r
  component : ∀ x, Connected n M p c x ↔ Connected n M q c x

theorem choose_parent (laws : Laws n M) (hcu : c < u) (hu : u < n)
    (hprice : p + 2 ≤ M c u) (missing : ¬ Ticket n M p c) :
    ∃ q, Parent n M p c u q := by
  have hb := laws.bound hcu hu
  have cc : Connected n M p c c := .refl (by omega) (by omega)
  have witness := Realised.of_edge cc hcu hu (by omega)
  obtain ⟨q, actual, least⟩ := least_nat witness
  obtain ⟨hpq, a, b, ca, hab, hn, hval⟩ := actual
  have gt : p < q := by
    rcases Nat.eq_or_lt_of_le hpq with rfl | lt
    · exact False.elim (missing ⟨a, b, ca, hab, hn, hval⟩)
    · exact lt
  have hq := least _ witness
  have eqv : ∀ x, Connected n M p c x ↔ Connected n M q c x := by
    intro x
    refine ⟨fun cx => ?_, fun cx => cx.weaken hpq⟩
    rcases cx.raise_or_eq laws least cc with rfl | e
    · exact .refl (by omega) (by omega)
    · exact e
  exact ⟨q, gt, by omega, ⟨a, b, (eqv a).mp ca, hab, hn, hval⟩, least, eqv⟩

theorem Parent.hidden (par : Parent n M p c u q) : ¬ Connected n M p c p := by
  intro h
  exact Nat.not_le_of_lt par.greater (((par.component p).mp h).bounds.2.2.1)

theorem Parent.higher {r : Nat} (par : Parent n M p c u q)
    (h : Connected n M p c x) (hr : p < r) (t : Ticket n M r x) : q ≤ r := by
  obtain ⟨a, b, xa, hab, hn, hval⟩ := t
  have le := Nat.le_of_lt hr
  exact par.least r ⟨le, a, b, h.trans (xa.weaken le), hab, hn, hval⟩

theorem Parent.before_cut (par : Parent n M p c u q) : p < c :=
  Nat.lt_of_lt_of_le par.greater par.ticket.bounds.1

/-! ## Ordered positions of ticket heads

An active pair consists of a logical price and **any** vertex in its component.
Several disjoint components of one price may therefore use distinct heads.
The temporary registry is allowed to include the ticket just issued, even
before an edge of the new maximum price has been created.
-/

def Prepared (n : Nat) (M : Nat → Nat → Nat) (p c r x : Nat) : Prop :=
  Ticket n M r x ∨ (r = p ∧ Connected n M p c x)

structure Registry (n : Nat) (M : Nat → Nat → Nat) (active : Nat → Nat → Prop) : Prop where
  bounds : ∀ {r x}, active r x → r ≤ x ∧ x < n
  move : ∀ {r x y}, active r x → Connected n M r x y → active r y
  cover : ∀ {r x}, Ticket n M r x → active r x

theorem ticket_registry : Registry n M (Ticket n M) :=
  ⟨Ticket.bounds, Ticket.move, fun t => t⟩

theorem prepared_registry : Registry n M (Prepared n M p c) := by
  constructor
  · rintro r x (t | ⟨rfl, h⟩)
    · exact t.bounds
    · exact h.bounds.2.2
  · rintro r x y (t | ⟨rfl, h⟩) line
    · exact Or.inl (t.move line)
    · exact Or.inr ⟨rfl, h.trans line⟩
  · exact fun t => Or.inl t

/-- The position clauses of §2. The upper bound at every member implements
the bound by the first member. The semantic clause excludes a semantic
point as a head unless its own logical price belongs to this component. -/
structure Placement (n : Nat) (M : Nat → Nat → Nat) (active : Nat → Nat → Prop)
    (C : Nat → Nat) (T : Nat → Nat → Nat) : Prop where
  registry : Registry n M active
  increasing : ∀ {x y}, x < y → y < n → C x < C y
  constant : ∀ {r x y}, active r x → Connected n M r x y → T r x = T r y
  lower : ∀ {r x}, active r x → C r ≤ T r x
  upper : ∀ {r x}, active r x → T r x ≤ C x
  semantic : ∀ {r x y}, active r x → y < n → T r x = C y → r = y ∧ Connected n M r x y
  unique : ∀ {r s x y}, active r x → active s y → T r x = T s y → r = s
  ordered : ∀ {r s x}, active r x → active s x → r < s → T r x < T s x

variable {C : Nat → Nat} {T : Nat → Nat → Nat} {active : Nat → Nat → Prop}

theorem Placement.diagonal (pos : Placement n M active C T)
    (t : active p x) (inK : Connected n M p x p) : T p x = C p := by
  rw [pos.constant t inK]
  have tp := pos.registry.move t inK
  exact Nat.le_antisymm (pos.upper tp) (pos.lower tp)

theorem Placement.intersect (pos : Placement n M active C T)
    (tx : active p x) (ty : active q y) (hpq : p < q)
    (xz : Connected n M p x z) (yz : Connected n M q y z) : T p x < T q y := by
  rw [pos.constant tx xz, pos.constant ty yz]
  exact pos.ordered (pos.registry.move tx xz) (pos.registry.move ty yz) hpq

/-- Old positions are read through e. The new head t is inserted just before
the old parent a. The gap may contain other auxiliary points as well. -/
structure InsertAt (e : Nat → Nat) (t a : Nat) : Prop where
  strict : ∀ {x y}, x < y → e x < e y
  left : ∀ {x}, x < a → e x < t
  right : t < e a

variable {e : Nat → Nat} {t a : Nat}

theorem InsertAt.mono (gap : InsertAt e t a) (h : x ≤ y) : e x ≤ e y := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (gap.strict lt)

theorem InsertAt.injective (gap : InsertAt e t a) (h : e x = e y) : x = y := by
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · exact False.elim (Nat.ne_of_lt (gap.strict lt) h)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (gap.strict gt) h.symm)

theorem InsertAt.fresh (gap : InsertAt e t a) (x : Nat) : t ≠ e x := by
  rcases Nat.lt_or_ge x a with lt | le
  · exact (Nat.ne_of_lt (gap.left lt)).symm
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le gap.right (gap.mono le))

/-- Extend an old assignment by a single new position. Values outside the
prepared registry impose no obligations. -/
noncomputable def issue (n : Nat) (M : Nat → Nat → Nat) (T : Nat → Nat → Nat)
    (e : Nat → Nat) (t r x : Nat) : Nat := by
  classical
  exact if Ticket n M r x then e (T r x) else t

theorem issue_old (old : Ticket n M q x) : issue n M T e t q x = e (T q x) := by
  simp [issue, old]

theorem issue_fresh (missing : ¬ Ticket n M p c) (cx : Connected n M p c x) :
    issue n M T e t p x = t := by
  have none : ¬ Ticket n M p x := fun h => missing (h.move cx.symm)
  simp [issue, none]

theorem Placement.issue_ordered (pos : Placement n M (Ticket n M) C T)
    (par : Parent n M p c u q) (gap : InsertAt e t (T q c))
    (missing : ¬ Ticket n M p c) {r s : Nat}
    (hr : Prepared n M p c r x) (hs : Prepared n M p c s x) (lt : r < s) :
    issue n M T e t r x < issue n M T e t s x := by
  rcases hr with old | ⟨rfl, cx⟩
  · rw [issue_old old]
    rcases hs with old' | ⟨rfl, cx⟩
    · rw [issue_old old']
      exact gap.strict (pos.ordered old old' lt)
    · rw [issue_fresh missing cx]
      exact gap.left (pos.intersect old par.ticket (Nat.lt_trans lt par.greater)
        (.refl old.bounds.1 old.bounds.2) ((par.component x).mp cx))
  · rw [issue_fresh missing cx]
    rcases hs with old | ⟨eq, _⟩
    · rw [issue_old old]
      have qx := (par.component x).mp cx
      refine Nat.lt_of_lt_of_le gap.right (gap.mono ?_)
      rw [pos.constant par.ticket qx]
      rcases Nat.eq_or_lt_of_le (par.higher cx lt old) with rfl | l
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (pos.ordered (par.ticket.move qx) old l)
    · omega

theorem Placement.issue (pos : Placement n M (Ticket n M) C T)
    (par : Parent n M p c u q) (gap : InsertAt e t (T q c))
    (missing : ¬ Ticket n M p c) :
    Placement n M (Prepared n M p c) (e ∘ C) (issue n M T e t) := by
  refine ⟨prepared_registry, fun h hn => gap.strict (pos.increasing h hn), ?_, ?_, ?_, ?_, ?_,
    fun hr hs lt => pos.issue_ordered par gap missing hr hs lt⟩
  · rintro r x y (old | ⟨rfl, cx⟩) xy
    · rw [issue_old old, issue_old (old.move xy), pos.constant old xy]
    · rw [issue_fresh missing cx, issue_fresh missing (cx.trans xy)]
  · rintro r x (old | ⟨rfl, cx⟩)
    · rw [issue_old old]
      exact gap.mono (pos.lower old)
    · rw [issue_fresh missing cx]
      have b := par.ticket.bounds
      exact Nat.le_of_lt (gap.left (Nat.lt_of_lt_of_le
        (pos.increasing par.greater (by omega)) (pos.lower par.ticket)))
  · rintro r x (old | ⟨rfl, cx⟩)
    · rw [issue_old old]
      exact gap.mono (pos.upper old)
    · rw [issue_fresh missing cx]
      have qx := (par.component x).mp cx
      refine Nat.le_of_lt (Nat.lt_of_lt_of_le gap.right (gap.mono ?_))
      rw [pos.constant par.ticket qx]
      exact pos.upper (par.ticket.move qx)
  · rintro r x y (old | ⟨rfl, cx⟩) hy eq
    · rw [issue_old old] at eq
      exact pos.semantic old hy (gap.injective eq)
    · rw [issue_fresh missing cx] at eq
      exact False.elim (gap.fresh (C y) eq)
  · rintro r s x y (old | ⟨rfl, cx⟩) (old' | ⟨rfl, cy⟩) eq
    · rw [issue_old old, issue_old old'] at eq
      exact pos.unique old old' (gap.injective eq)
    · rw [issue_old old, issue_fresh missing cy] at eq
      exact False.elim (gap.fresh _ eq.symm)
    · rw [issue_fresh missing cx, issue_old old'] at eq
      exact False.elim (gap.fresh _ eq)
    · rfl

/-! ## Reading actual rows

The target score is zero for an empty permission and `j+1` for row `j`.
The row number of a head is local to this layer and this finite stage.
Only full ancestors of the *same* target are compared by their rows.
-/

structure Realization (n : Nat) (M : Nat → Nat → Nat) (active : Nat → Nat → Prop)
    (C : Nat → Nat) (T : Nat → Nat → Nat) (Full : Nat → Nat → Prop)
    (row : Nat → Nat) (score : Nat → Nat → Nat) : Prop extends Placement n M active C T where
  serve : ∀ {p x}, active p x → Full (T p x) (C x)
  strict : ∀ {a b z}, Full a z → Full b z → a < b → row a < row b
  self : ∀ {x}, x < n → Full (C x) (C x)
  diag : ∀ {x}, x < n → row (C x) + 1 ≤ score (C x) (C x)
  edge : ∀ {p x y}, x < y → y < n → M x y = p + 1 →
    row (T p x) + 1 ≤ score (C x) (C y)

variable {Full : Nat → Nat → Prop} {row : Nat → Nat} {score : Nat → Nat → Nat}

theorem Realization.issue {Full' : Nat → Nat → Prop} {row' : Nat → Nat}
    {score' : Nat → Nat → Nat}
    (old : Realization n M (Ticket n M) C T Full row score)
    (laws : Laws n M) (par : Parent n M p c u q) (gap : InsertAt e t (T q c))
    (missing : ¬ Ticket n M p c)
    (lift : ∀ {a b}, Full a b → Full' (e a) (e b))
    (link : Full' t (e (T q c)))
    (trans : ∀ {a b d}, Full' a b → Full' b d → Full' a d)
    (transport : ∀ {a b d}, b ≤ d → row a + 1 ≤ score b d → Full a b → Full a d →
      row' (e a) + 1 ≤ score' (e b) (e d))
    (strict : ∀ {a b z}, Full' a z → Full' b z → a < b → row' a < row' b) :
    Realization n M (Prepared n M p c) (e ∘ C) (issue n M T e t) Full' row' score' := by
  refine ⟨old.toPlacement.issue par gap missing, ?_, strict,
    fun hx => lift (old.self hx),
    fun hx => transport (Nat.le_refl _) (old.diag hx) (old.self hx) (old.self hx), ?_⟩
  · rintro r x (prev | ⟨rfl, cx⟩)
    · rw [issue_old prev]
      exact lift (old.serve prev)
    · rw [issue_fresh missing cx]
      have qx := (par.component x).mp cx
      apply trans link
      rw [old.constant par.ticket qx]
      exact lift (old.serve (par.ticket.move qx))
  · intro r x y hxy hy val
    have tx := (edge_ticket laws hxy hy val).1
    rw [issue_old tx]
    apply transport (Nat.le_of_lt (old.increasing hxy hy)) (old.edge hxy hy val) (old.serve tx)
    have xy : Connected n M r x y := .edge tx.bounds.1 hxy hy (by omega)
    rw [old.constant tx xy]
    exact old.serve (tx.move xy)

theorem Realization.row_lt (w : Realization n M active C T Full row score)
    (tx : active p x) (ty : active q y) (hpq : p < q)
    (xz : Connected n M p x z) (yz : Connected n M q y z) :
    row (T p x) < row (T q y) := by
  rw [w.constant tx xz, w.constant ty yz]
  have tz := w.registry.move tx xz
  have tz' := w.registry.move ty yz
  exact w.strict (w.serve tz) (w.serve tz') (w.ordered tz tz' hpq)

theorem Realization.row_le (w : Realization n M active C T Full row score)
    (tx : active p x) (ty : active q y) (hpq : p ≤ q)
    (xz : Connected n M p x z) (yz : Connected n M q y z) :
    row (T p x) ≤ row (T q y) := by
  rcases Nat.eq_or_lt_of_le hpq with rfl | lt
  · rw [w.constant tx xz, w.constant ty yz]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (w.row_lt tx ty lt xz yz)

theorem Realization.read (w : Realization n M active C T Full row score)
    (laws : Laws n M) (tc : active p c)
    (cx : Connected n M p c x) (hxy : x ≤ y) (hy : y < n)
    (bound : p + 1 ≤ M x y) : row (T p c) + 1 ≤ score (C x) (C y) := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · rw [w.constant tc cx]
    have tx := w.registry.move tc cx
    rcases Nat.eq_or_lt_of_le (w.upper tx) with eq | gt
    · rw [eq]
      exact w.diag hy
    · have := w.strict (w.serve tx) (w.self hy) gt
      have := w.diag hy
      omega
  · obtain ⟨q, val⟩ : ∃ q, M x y = q + 1 := ⟨M x y - 1, by omega⟩
    have tx := w.registry.cover (edge_ticket laws lt hy val).1
    have b := w.registry.bounds tx
    have := w.row_le tc tx (by omega) cx (.refl b.1 b.2)
    have := w.edge lt hy val
    omega

/-- Every full semantic edge, including a lower-layer prerequisite of a
payment, is realised as a full target edge. -/
theorem Realization.full_semantic (w : Realization n M active C T Full row score)
    (hxy : x ≤ y) (hy : y < n) (h : M x y = x + 1) : Full (C x) (C y) := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · exact w.self hy
  have xx : Connected n M x x x := .refl (Nat.le_refl _) (Nat.lt_trans lt hy)
  have xy : Connected n M x x y := .edge (Nat.le_refl _) lt hy (by omega)
  have tx := w.registry.cover (show Ticket n M x x from ⟨x, y, xx, lt, hy, h⟩)
  have served := w.serve (w.registry.move tx xy)
  rw [← w.constant tx xy, w.diagonal tx xx] at served
  exact served

/-- Preparation needs at most one new ticket. -/
theorem prepare_control (laws : Laws n M)
    {H θ : Nat} (hcu : c < u) (hu : u < n) (val : M c u = H + 1) (control : θ ≤ H) :
    (∀ p, θ = p + 1 → Ticket n M p c) ∨
    ∃ p q, θ = p + 1 ∧ ¬ Ticket n M p c ∧ Parent n M p c u q ∧
      ∀ r, θ = r + 1 → Prepared n M p c r c := by
  cases θ with
  | zero => exact Or.inl (fun _ e => by omega)
  | succ p =>
      by_cases h : Ticket n M p c
      · exact Or.inl (fun r e => (show p = r by omega) ▸ h)
      obtain ⟨q, par⟩ := choose_parent laws hcu hu (by omega) h
      have pc := par.before_cut
      refine Or.inr ⟨p, q, rfl, h, par, fun r eq => ?_⟩
      exact Or.inr ⟨by omega, .refl (by omega) (by omega)⟩

/-- On a complete initial source table every ticket is carried by its
semantic point. This works for any strictly increasing initial spacing,
in particular spacing three for one head and its two private points. -/
theorem full_initial
    (src : ∀ {x y}, x < y → y < n → M x y = x + 1)
    (inc : ∀ {x y}, x < y → y < n → C x < C y)
    (allFull : ∀ {x y}, x ≤ y → y < n → Full (C x) (C y))
    (allScores : ∀ {x y}, x ≤ y → y < n → row (C x) + 1 ≤ score (C x) (C y))
    (strict : ∀ {a b z}, Full a z → Full b z → a < b → row a < row b) :
    Realization n M (Ticket n M) C (fun p _ => C p) Full row score := by
  have inj : ∀ {a b}, a < n → b < n → C a = C b → a = b := by
    intro a b ha hb eq
    rcases Nat.lt_trichotomy a b with lt | e | gt
    · exact False.elim (Nat.ne_of_lt (inc lt hb) eq)
    · exact e
    · exact False.elim (Nat.ne_of_lt (inc gt ha) eq.symm)
  have reach : ∀ {p x}, Ticket n M p x → Connected n M p x p := by
    intro p x tx
    have hb := tx.bounds
    rcases Nat.eq_or_lt_of_le hb.1 with rfl | lt
    · exact .refl (Nat.le_refl _) hb.2
    · exact Connected.symm (.edge (Nat.le_refl _) lt hb.2 (Nat.le_of_eq (src lt hb.2).symm))
  refine ⟨⟨ticket_registry, inc, fun _ _ => rfl, fun _ => Nat.le_refl _, ?_, ?_, ?_, ?_⟩,
    fun tx => allFull tx.bounds.1 tx.bounds.2, strict,
    fun hn => allFull (Nat.le_refl _) hn, fun hn => allScores (Nat.le_refl _) hn, ?_⟩
  · intro p x tx
    rcases Nat.eq_or_lt_of_le tx.bounds.1 with rfl | lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (inc lt tx.bounds.2)
  · intro p x y tx hy eq
    have hb := tx.bounds
    have e : p = y := inj (by omega) hy eq
    exact ⟨e, e ▸ reach tx⟩
  · intro r s x y tx ty eq
    have hx := tx.bounds
    have hy := ty.bounds
    exact inj (by omega) (by omega) eq
  · intro r s x _ ty lt
    have hy := ty.bounds
    exact inc lt (by omega)
  · intro p x y hxy hy hp
    have := src hxy hy
    have eq : p = x := by omega
    subst p
    exact allScores (Nat.le_of_lt hxy) hy

/-- Payment at the full old root H, including nonmaximal source controls.
The number θ is both the zero-based source control and the encoded price
of its predecessor. At θ = 0 every seam request is empty. In the target
the encoded cutoff for a payment at row j is j itself. -/
theorem Realization.payment (w : Realization n M active C T Full row score)
    (laws : Laws n M) (diagonal : ∀ {a}, a < n → M a a = a + 1)
    {H θ : Nat} (hcu : c < u) (hu : u < n) (val : M c u = H + 1)
    (control : θ ≤ H) (ready : ∀ p, θ = p + 1 → active p c) :
    row (T H c) + 1 ≤ score (C c) (C u) ∧
    ∀ {x y z : Nat}, x < u → c ≤ y → y < n →
      min (min θ (M x u)) (M c y) = z + 1 →
      active z c ∧ Connected n M z c x ∧ Connected n M z c y ∧ T z c < C c ∧
        row (T z c) + 1 ≤ min (min (row (T H c)) (score (C x) (C u))) (score (C c) (C y)) := by
  refine ⟨w.edge hcu hu val, ?_⟩
  intro x y z hxu hcy hy seam
  have hc := Nat.lt_trans hcu hu
  have Hc := laws.bound hcu hu
  have hx := laws.bound hxu hu
  have cc : Connected n M z c c := .refl (by omega) hc
  have cu : Connected n M z c u := .edge (by omega) hcu hu (by omega)
  have xu : Connected n M z x u := .edge (by omega) hxu hu (by omega)
  have cx := cu.trans xu.symm
  have cy : Connected n M z c y := by
    rcases Nat.eq_or_lt_of_le hcy with rfl | lt
    · exact cc
    · exact .edge (by omega) lt hy (by omega)
  have tz : active z c := by
    by_cases eq : θ = z + 1
    · exact ready z eq
    by_cases eq' : M x u = z + 1
    · exact w.registry.cover ((edge_ticket laws hxu hu eq').1.move cx.symm)
    rcases Nat.eq_or_lt_of_le hcy with rfl | lt
    · have := diagonal hc
      omega
    · exact w.registry.cover (edge_ticket laws lt hy (p := z) (by omega)).1
  have th := w.registry.cover (edge_ticket laws hcu hu val).1
  have lt : z < H := by omega
  have head := Nat.lt_of_lt_of_le (w.ordered tz th lt) (w.upper th)
  refine ⟨tz, cx, cy, head, ?_⟩
  have pay := w.strict (w.serve tz) (w.serve th) (w.ordered tz th lt)
  have left := w.read laws tz cx (Nat.le_of_lt hxu) hu (by omega)
  have right := w.read laws tz cc hcy hy (by omega)
  omega

end OneY.PairPTO.Components
