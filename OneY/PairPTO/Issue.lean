import OneY.PairPTO.Components
import OneY.PairPTO.Score

/-!
# Issuing a lower ticket at a real geometric position

The three operations are two supply payments at the private pair,
then a top-layer payment at its head. All positions below are physical
target positions, including p and q, which are the semantic points for
the new and old logical prices respectively.
-/

namespace OneY.PairPTO.Scores

open Price (old old_of_lt old_of_ge old_cut)
open Score (Full copy_internal)

structure Private (D : Scores) (s n q t x y : Nat) : Prop where
  lower : q ≤ t
  left : t < x
  right : x < y
  bound : y < n
  topLeft : 0 < D (s - 1) t x
  topRight : 0 < D (s - 1) t y
  supply : Full (D 0) n q x
  read : D 0 q q ≤ D 0 x y

variable {D E : Scores} {s n m p q t x y a : Nat} {e : Nat → Nat}

theorem Private.preserve (priv : Private D s n q t x y) (h : Valid D s n) (hs : 1 < s)
    (prep : Prepare s n D m E e) : Private E s m (e q) (e t) (e x) (e y) :=
  ⟨prep.mono priv.lower, prep.strict priv.left, prep.strict priv.right, prep.slot priv.bound,
    Nat.lt_of_lt_of_le priv.topLeft (prep.ge (Nat.le_of_lt priv.left)),
    Nat.lt_of_lt_of_le priv.topRight
      (prep.ge (Nat.le_of_lt (Nat.lt_trans priv.left priv.right))),
    prep.full priv.supply,
    prep.read h (by omega) (Nat.le_of_lt priv.right) priv.supply priv.read⟩

theorem Private.initial (h : t + 2 < n) : Private initial s n t t (t + 1) (t + 2) :=
  ⟨Nat.le_refl _, by omega, by omega, h, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    ⟨by omega, by omega, rfl⟩, Nat.le_succ _⟩

/-- Exactly what the two supply payments furnish. The first two copies
are at x and y. The old x is now at z and all points before x were fixed. -/
structure Supplied (D E : Scores) (s n m p t x y z : Nat) (e : Nat → Nat) : Prop where
  prep : Prepare s n D m E e
  fixed : ∀ {a}, a < x → e a = a
  cut : e x = z
  after : y < z
  topLeft : 0 < E (s - 1) t x
  topRight : 0 < E (s - 1) t y
  read : E 0 p p ≤ E 0 x y
  incoming : ∀ {a}, a < x → Full (D 0) n a x → Full (E 0) m a x ∧ Full (E 0) m a y

theorem Private.supply_twice (priv : Private D s n q t x y)
    (h : Valid D s n) (hs : 1 < s) (hp : p < q) (px : Full (D 0) n p x) :
    ∃ m E e z, Supplied D E s n m p t x y z e := by
  have htx := priv.left
  have hxy := priv.right
  have hyn := priv.bound
  have hqt := priv.lower
  have hpx : p < x := by omega
  have h0 : 0 < s := by omega
  have v := h.layer h0
  have qn : q < n := by omega
  let j := Score.row (D 0) q
  let z := y + (y - x)
  let A := copy D x y 0 j
  let b := old x y
  let n₁ := n + (y - x)
  have pay : j + 1 ≤ D 0 x y := by
    dsimp [j]
    rw [v.row qn]
    exact priv.read
  have first : Prepare s n D n₁ A b := Prepare.one hxy hyn h0 pay
  have hyz : y < z := by unfold z; omega
  have hzn : z < n₁ := by unfold z n₁; omega
  have cut₁ : b x = y := old_cut hxy
  have end₁ : b y = z := old_of_ge (Nat.le_of_lt hxy)
  have pay' := Nat.le_trans pay (first.ge (Nat.le_of_lt hxy))
  rw [cut₁, end₁] at pay'
  let B := copy A y z 0 j
  let d := old y z
  let n₂ := n₁ + (z - y)
  have second : Prepare s n₁ A n₂ B d := Prepare.one hyz hzn h0 pay'
  have t₁ : b t = t := old_of_lt htx
  have top₁ := Nat.lt_of_lt_of_le priv.topLeft (first.ge (Nat.le_of_lt htx))
  rw [t₁, cut₁] at top₁
  have early : ∀ {i a w}, w < z → B i a w = A i a w :=
    fun hw => copy_internal hw
  have start : ∀ {i a w}, w < y → A i a w = D i a w :=
    fun hw => copy_internal hw
  refine ⟨n₂, B, d ∘ b, z, first.trans second, ?_, ?_, hyz, ?_, ?_, ?_, ?_⟩
  · intro a ax
    rw [Function.comp_apply, show b a = a from old_of_lt ax]
    exact old_of_lt (Nat.lt_trans ax hxy)
  · rw [Function.comp_apply, cut₁]
    exact old_cut hyz
  · rw [early (Nat.lt_trans hxy hyz), start hxy]
    exact priv.topLeft
  · rw [early hyz]
    exact top₁
  · have pj : Score.row (D 0) p < j := v.strict_rows px priv.supply hp
    have prior : D 0 p p ≤ j := by
      rw [← v.row (by omega : p < n)]
      exact pj
    have ret : A 0 x y = min (min j (D 0 x y)) (D 0 x x) := by
      have ret := Score.copy_pay (D := D 0) (j := j) (k := 0)
        hxy (Nat.le_refl _) hxy (Nat.le_refl _)
      rw [old_cut hxy] at ret
      exact ret
    rw [early (by omega : p < z), start (by omega : p < y), early hyz, ret]
    have := v.bound hxy hyn
    omega
  · intro a ax f
    have ay := Nat.lt_trans ax hxy
    have hA : Full (A 0) n₁ a x := by
      refine ⟨f.le, by unfold n₁; omega, ?_⟩
      rw [start hxy, start ay]
      exact f.score
    have hA' := first.full f
    rw [cut₁, show b a = a from old_of_lt ax] at hA'
    have hB : ∀ {w}, w < z → Full (A 0) n₁ a w → Full (B 0) n₂ a w := by
      intro w wz g
      have wn := g.valid
      refine ⟨g.le, by unfold n₂; omega, ?_⟩
      rw [early wz, early (Nat.lt_trans ay hyz)]
      exact g.score
    exact ⟨hB (Nat.lt_trans hxy hyz) hA, hB hyz hA'⟩

/-- All old points are preserved. The new package occupies the three
specified positions before the old head t. Earlier semantic points
which served the old head and its package also serve the new ones. -/
structure Issued (D E : Scores) (s n m p t x y : Nat) (e : Nat → Nat) : Prop where
  prep : Prepare s n D m E e
  fixed : ∀ {a}, a < t → e a = a
  gap : Components.InsertAt e t t
  package : Private E s m (e p) t x y
  disjoint : y < e t
  link : ∀ {i}, i < s - 1 → Full (E i) m t (e t)
  incoming : ∀ {a}, a < t → Full (D 0) n a t → Full (D 0) n a x →
    Full (E 0) m (e a) t ∧ Full (E 0) m (e a) x ∧ Full (E 0) m (e a) y

/-- The parent ticket need not be a nonsemantic point. In particular
the proof works when q = t. -/
theorem Private.issue (priv : Private D s n q t x y)
    (h : Valid D s n) (hs : 1 < s) (hp : p < q) (px : Full (D 0) n p x) :
    ∃ m E e, Issued D E s n m p t x y e := by
  obtain ⟨l, A, b, z, supplied⟩ := priv.supply_twice h hs hp px
  have xy := priv.right
  have tx := priv.left
  have yz := supplied.after
  have txz : t < z := by omega
  have zl : z < l := by
    rw [← supplied.cut]
    exact supplied.prep.slot (Nat.lt_trans priv.right priv.bound)
  have v := supplied.prep.valid h
  have hk : s - 1 < s := by omega
  have pay : 0 + 1 ≤ A (s - 1) t z := by
    have hleft := Nat.lt_of_lt_of_le priv.topLeft (supplied.prep.ge (Nat.le_of_lt tx))
    rw [supplied.fixed tx, supplied.cut] at hleft
    exact hleft
  let B := copy A t z (s - 1) 0
  let m := l + (z - t)
  let e := old t z ∘ b
  have last : Prepare s l A m B (old t z) := Prepare.one txz zl hk pay
  have total : Prepare s n D m B e := supplied.prep.trans last
  have fixed : ∀ {a}, a < t → e a = a := by
    intro a ha
    unfold e
    rw [Function.comp_apply, supplied.fixed (Nat.lt_trans ha tx), old_of_lt ha]
  have cut : e t = z := by
    unfold e
    rw [Function.comp_apply, supplied.fixed tx, old_cut txz]
  have equal : ∀ {i a w}, w < z → B i a w = A i a w :=
    fun hw => copy_internal hw
  have early : ∀ {i a w}, w < z → Full (A i) l a w → Full (B i) m a w := by
    intro i a w wz f
    refine ⟨f.le, by unfold m; omega, ?_⟩
    rw [equal wz, equal (Nat.lt_of_le_of_lt f.le wz)]
    exact f.score
  have pt := Nat.lt_of_lt_of_le hp priv.lower
  have ptx := Nat.lt_trans pt tx
  have xz := Nat.lt_trans xy yz
  refine ⟨m, B, e, total, fixed, ⟨total.strict, ?_, by rw [cut]; exact txz⟩,
    ?_, by rw [cut]; exact yz, ?_, ?_⟩
  · intro a ha
    rw [fixed ha]
    exact ha
  · rw [fixed pt]
    refine ⟨Nat.le_of_lt pt, tx, xy, by unfold m; omega, ?_, ?_,
      early xz (supplied.incoming ptx px).1, ?_⟩
    · rw [equal xz]
      exact supplied.topLeft
    · rw [equal yz]
      exact supplied.topRight
    · rw [equal (Nat.lt_trans pt txz), equal yz]
      exact supplied.read
  · intro i hi
    have lower := v.lower hi hk txz zl pay
    have full := (v.layer (Nat.lt_trans hi hk)).copy_full_below (j := 0)
      txz zl (Nat.le_refl _) txz hi lower lower (.refl (Nat.lt_trans txz zl))
    unfold e
    rw [Function.comp_apply, supplied.fixed tx]
    exact full
  · intro a ha at' ax
    have ax' := Nat.lt_trans ha tx
    have fa := supplied.prep.full at'
    rw [supplied.fixed ax', supplied.fixed tx] at fa
    have incoming := supplied.incoming ax' ax
    rw [fixed ha]
    exact ⟨early txz fa, early xz incoming.1, early yz incoming.2⟩

/-! ## Application to interpreted source layers -/

open Components

variable {r i c u : Nat} {M T : Nat → Nat → Nat}
  {C : Nat → Nat} {active : Nat → Nat → Prop}

/-- Realize one logical layer at layer i of a geometric score table. -/
abbrev Interprets (D : Scores) (n i r : Nat) (M : Nat → Nat → Nat) (active : Nat → Nat → Prop)
    (C : Nat → Nat) (T : Nat → Nat → Nat) : Prop :=
  Realization r M active C T (Full (D i) n) (Score.row (D i)) (D i)

/-- Auxiliary payments leave the interpretation of every unmodified
source layer intact. -/
theorem Prepare.realization (prep : Prepare s n D m E e) (h : Valid D s n) (hi : i < s)
    (old : Interprets D n i r M active C T) (laws : Laws r M) :
    Interprets E m i r M active (e ∘ C) (fun p x => e (T p x)) := by
  have inj : ∀ {a b}, e a = e b → a = b := by
    intro a b eq
    rcases Nat.lt_trichotomy a b with lt | mid | gt
    · exact False.elim (Nat.ne_of_lt (prep.strict lt) eq)
    · exact mid
    · exact False.elim (Nat.ne_of_lt (prep.strict gt) eq.symm)
  refine ⟨⟨old.registry, fun a b => prep.strict (old.increasing a b),
    fun t path => congrArg e (old.constant t path), fun t => prep.mono (old.lower t),
    fun t => prep.mono (old.upper t), fun t hn eq => old.semantic t hn (inj eq),
    fun t g eq => old.unique t g (inj eq), fun t g lt => prep.strict (old.ordered t g lt)⟩,
    fun t => prep.full (old.serve t), ((prep.valid h).layer hi).strict_rows,
    fun b => prep.full (old.self b),
    fun b => prep.transport h hi (Nat.le_refl _) (old.diag b) (old.self b), ?_⟩
  intro p x y hxy hy hp
  exact prep.transport h hi (Nat.le_of_lt (old.increasing hxy hy)) (old.edge hxy hy hp)
    (old.serve (old.registry.cover (edge_ticket laws hxy hy hp).1))

/-- Combining the genuine three-payment construction and the minimum
price choice gives the new service and order invariants with no assumed
transport law for the target. -/
theorem Issued.realization
    (fresh : Issued D E s n m (C p) (T q c) x y e)
    (h : Valid D s n) (hi : i < s - 1)
    (old : Interprets D n i r M (Ticket r M) C T) (laws : Laws r M)
    (par : Parent r M p c u q) (missing : ¬ Ticket r M p c) :
    Interprets E m i r M (Prepared r M p c) (e ∘ C) (issue r M T e (T q c)) := by
  have lo : i < s := by omega
  have v := (fresh.prep.valid h).layer lo
  exact old.issue laws par fresh.gap missing fresh.prep.full (fresh.link hi)
    (fun a b => a.trans b v)
    (fun lt val f _ => fresh.prep.transport h lo lt val f) v.strict_rows

end OneY.PairPTO.Scores
