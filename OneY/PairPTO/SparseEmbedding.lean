import OneY.PairPTO.Sparse
import OneY.PairPTO.ThresholdLimit

/-!
# Minimality of the sparse canonical construction

The target is an arbitrary reflection pair. Its order is only assumed
transitive for extension. Every current position below the upper endpoint
is included in the request, so all old positions before the cut are fixed.
Only positive atoms are required. There is no preservation condition on
absent edges.
-/

namespace OneY.PairPTO.Sparse

open OneY.RootIndexed
open Price (old old_of_lt old_of_ge old_lt old_cut old_strict)

variable {X : Type} {L : X → X → Prop} {r n c u k θ i p x y : Nat}
  {W : Pair r L} {M : Prices} {f g : Nat → X}

/-- A positive representation on the finite triangle. Coordinates are
the current physical positions of the sparse stage. -/
structure Maps (W : Pair r L) (n : Nat) (M : Prices) (f : Nat → X) : Prop where
  ordered : ∀ {x y}, x < y → y < n → L (f x) (f y)
  positive : ∀ {i p x y}, i < r → x < y → y < n → p + 1 ≤ M i x y →
    W.rel i (f p) (f x) (f y)

namespace Maps

private def universeAtoms (r u : Nat) : List Atom :=
  (List.range r).flatMap fun i => (List.range u).flatMap fun p =>
    (List.range u).flatMap fun x => (List.range u).map fun y => ⟨i, p, x, y⟩

private def universeTop (r u : Nat) : List TopAtom :=
  (List.range r).flatMap fun i => (List.range u).flatMap fun p =>
    (List.range u).map fun x => ⟨i, p, x⟩

private def internal (M : Prices) (r u : Nat) : List Atom :=
  (universeAtoms r u).filter fun d =>
    decide (d.root ≤ d.parent ∧ d.parent < d.child ∧
      d.root + 1 ≤ M d.layer d.parent d.child)

private def external (M : Prices) (r u k θ : Nat) : List TopAtom :=
  (universeTop r u).filter fun d =>
    decide (d.root ≤ d.parent ∧ d.root + 1 ≤ M d.layer d.parent u ∧
      (d.layer < k ∨ (d.layer = k ∧ d.root < θ)))

private theorem mem_internal {d : Atom} :
    d ∈ internal M r u ↔ d.layer < r ∧ d.root < u ∧ d.parent < u ∧ d.child < u ∧
      d.root ≤ d.parent ∧ d.parent < d.child ∧ d.root + 1 ≤ M d.layer d.parent d.child := by
  rcases d with ⟨i,p,x,y⟩
  simp [internal, universeAtoms, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, b, hb, c, hc, e, he, rfl, rfl, rfl, rfl⟩, q⟩
    exact ⟨ha,hb,hc,he,q⟩
  · rintro ⟨ha,hb,hc,he,q⟩
    exact ⟨⟨i,ha,p,hb,x,hc,y,he,rfl,rfl,rfl,rfl⟩,q⟩

private theorem mem_external {d : TopAtom} :
    d ∈ external M r u k θ ↔ d.layer < r ∧ d.root < u ∧ d.parent < u ∧
      d.root ≤ d.parent ∧ d.root + 1 ≤ M d.layer d.parent u ∧
      (d.layer < k ∨ (d.layer = k ∧ d.root < θ)) := by
  rcases d with ⟨i,p,x⟩
  simp [external, universeTop, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩, q⟩
    exact ⟨ha,hb,hc,q⟩
  · rintro ⟨ha,hb,hc,q⟩
    exact ⟨⟨i,ha,p,hb,x,hc,rfl,rfl,rfl⟩,q⟩

private def input (M : Prices) (r u : Nat) : Diagram where
  size := u
  atoms := internal M r u
  valid := by
    intro d hd
    obtain ⟨_, _, _, hy, px, xy, _⟩ := mem_internal.mp hd
    exact ⟨px, xy, hy⟩

private structure Response (W : Pair r L) (M : Prices) (c u k θ : Nat)
    (f g : Nat → X) : Prop where
  copied : Maps W u M g
  fixed : ∀ {x}, x < c → g x = f x
  below : ∀ {x}, x < u → L (g x) (f c)
  template : ∀ {i p x}, i < r → x < u → p + 1 ≤ M i x u →
    (i < k ∨ (i = k ∧ p < θ)) → W.rel i (g p) (g x) (f c)

private theorem respond (w : Maps W n M f)
    (valid : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x + 1)
    (hcu : c < u) (hu : u < n) (hk : k < r) (pay : θ + 1 ≤ M k c u) :
    ∃ g, Response W M c u k θ f g := by
  have cut := valid hk hcu hu
  have G : Representation L (fun _ => True) W.rel (input M r u) f := by
    refine ⟨fun _ _ => trivial, fun _ _ xy yu => w.ordered xy (Nat.lt_trans yu hu), ?_⟩
    intro d hd
    obtain ⟨hi, _, _, hy, _, xy, h⟩ := mem_internal.mp hd
    exact w.positive hi xy (Nat.lt_trans hy hu) h
  have good : ∀ d ∈ external M r u k θ, d.Valid u := by
    intro d hd
    obtain ⟨_, _, hx, px, _⟩ := mem_external.mp hd
    exact ⟨px, hx⟩
  have adm : ∀ d ∈ external M r u k θ, Admissible L k c (f θ) f d := by
    intro d hd
    exact admissible_of_root_position L _ W.rel f G hcu (by omega) d
      (mem_external.mp hd).2.2.2.2.2
  have actual : ∀ d ∈ external M r u k θ, d.Holds W.rel f (f u) := by
    intro d hd
    obtain ⟨hi, _, hx, _, h, _⟩ := mem_external.mp hd
    exact w.positive hi hx hu h
  obtain ⟨g, inner, fixed, below, temp⟩ :=
    W.reflect (input M r u) c k (f θ) (f u) f (external M r u k θ) hcu G trivial
      (fun _ xu => w.ordered xu hu) (w.positive hk hcu hu pay) good adm actual
  refine ⟨g, ⟨fun xy yu => inner.ordered _ _ xy yu, ?_⟩, fun h => fixed _ h,
    fun h => below _ h, ?_⟩
  · intro i p x y hi xy yu h
    have bound := valid hi xy (Nat.lt_trans yu hu)
    exact inner.relations ⟨i,p,x,y⟩ (mem_internal.mpr
      ⟨hi, by dsimp; omega, Nat.lt_trans xy yu, yu, by dsimp; omega, xy, h⟩)
  · intro i p x hi xu h ok
    have bound := valid hi xu hu
    exact temp ⟨i,p,x⟩ (mem_external.mpr ⟨hi, by dsimp; omega, xu, by dsimp; omega, h, ok⟩)

private def splice (f g : Nat → X) (c u x : Nat) : X :=
  if x < u then g x else f (x - (u-c))

private theorem Response.fixed_old (h : Response W M c u k θ f g) (hcu : c < u) (x : Nat) :
    splice f g c u (old c u x) = f x := by
  by_cases lt : x < c
  · rw [old_of_lt lt, splice, if_pos (Nat.lt_trans lt hcu), h.fixed lt]
  · rw [old_of_ge (by omega : c ≤ x), splice, if_neg (by omega : ¬ x+(u-c)<u),
      Nat.add_sub_cancel]

private theorem Response.sorted (h : Response W M c u k θ f g)
    (w : Maps W n M f) (tr : ∀ {a b d}, L a b → L b d → L a d)
    (hcu : c < u) (hxy : x < y) (hy : y < n+(u-c)) :
    L (splice f g c u x) (splice f g c u y) := by
  by_cases yu : y < u
  · simp only [splice, if_pos yu, if_pos (Nat.lt_trans hxy yu)]
    exact h.copied.ordered hxy yu
  simp only [splice, if_neg yu]
  split
  · next xu =>
      rcases Nat.eq_or_lt_of_le (by omega : c ≤ y-(u-c)) with eq | lt
      · rw [← eq]
        exact h.below xu
      · exact tr (h.below xu) (w.ordered lt (by omega))
  · exact w.ordered (by omega) (by omega)

private theorem Response.retained (h : Response W M c u k θ f g)
    (w : Maps W n M f) (tr : ∀ {a b d}, L a b → L b d → L a d)
    (valid : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x + 1)
    (hcu : c < u) (hi : i < r) (hxy : x < y) (hy : y < n)
    (edge : p + 1 ≤ Price.liftPrice c u (M i x y)) :
    W.rel i (splice f g c u p) (splice f g c u (old c u x))
      (splice f g c u (old c u y)) := by
  have pos : 0 < M i x y := by
    unfold Price.liftPrice at edge
    split at edge <;> omega
  obtain ⟨q, val⟩ : ∃ q, M i x y = q + 1 := ⟨M i x y - 1, by omega⟩
  have bound := valid hi hxy hy
  have qn : q < n := by omega
  have before : W.rel i (splice f g c u (old c u q)) (splice f g c u (old c u x))
      (splice f g c u (old c u y)) := by
    rw [h.fixed_old hcu, h.fixed_old hcu, h.fixed_old hcu]
    exact w.positive hi hxy hy (Nat.le_of_eq val.symm)
  rw [val, Price.liftPrice_succ] at edge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ edge) with rfl | lt
  · exact before
  · exact W.weaken (h.sorted w tr hcu lt (old_lt qn)) before

end Maps

/-- A sparse update has two independent sources of atoms on the old
side. Both must be supported, including for a frozen sender. -/
theorem Maps.extend (w : Maps W n M f) (tr : ∀ {a b d}, L a b → L b d → L a d)
    (valid : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x + 1)
    (hcu : c < u) (hu : u < n) (hk : k < r) (pay : θ + 1 ≤ M k c u) :
    ∃ v, Maps W (n+(u-c)) (copy M c u k θ) v ∧ ∀ x, v (old c u x) = f x := by
  obtain ⟨g, h⟩ := w.respond valid hcu hu hk pay
  refine ⟨splice f g c u, ⟨h.sorted w tr hcu, ?_⟩, h.fixed_old hcu⟩
  intro i p x y hi xy yn edge
  by_cases yu : y < u
  · rw [copy, if_pos yu] at edge
    have := valid hi xy (Nat.lt_trans yu hu)
    simp only [splice, if_pos yu, if_pos (Nat.lt_trans xy yu), if_pos (show p < u by omega)]
    exact h.copied.positive hi xy yu edge
  rw [copy, if_neg yu] at edge
  have maxSplit {a b n : Nat} (h : n ≤ max a b) : n ≤ a ∨ n ≤ b := by omega
  rcases maxSplit edge with kept | tmpl
  · split at kept
    · next oldXY =>
      have yy : old c u (y-(u-c)) = y := by
        rw [old_of_ge (by omega : c ≤ y-(u-c))]
        omega
      have yy' : y-(u-c) < n := by omega
      by_cases xc : x < c
      · rw [if_pos xc] at kept
        have g := h.retained w tr valid hcu hi (by omega : x < y-(u-c)) yy' kept
        rw [yy, old_of_lt xc] at g
        exact g
      · rw [if_neg xc] at kept
        have g := h.retained w tr valid hcu hi (by omega : x-(u-c) < y-(u-c)) yy' kept
        have xx : old c u (x-(u-c)) = x := by
          rw [old_of_ge (by omega : c ≤ x-(u-c))]
          omega
        rw [xx, yy] at g
        exact g
    · omega
  · split at tmpl
    · next ret =>
      obtain ⟨eq, xu⟩ := ret
      subst y
      obtain ⟨allowed, val⟩ := Nat.le_min.mp tmpl
      have px := valid hi xu hu
      have pu : p < u := by omega
      have req : i < k ∨ (i = k ∧ p < θ) := by
        split at allowed
        · exact Or.inl (by assumption)
        · split at allowed <;> omega
      simp only [splice, if_pos pu, if_pos xu, if_neg (Nat.lt_irrefl u),
        show u-(u-c) = c by omega]
      exact h.template hi xu val req
    · omega

/-- Labeling of every current position of a particular stage. -/
structure Assignment (W : Pair r L) (s : Stage r) where
  label : Nat → X
  maps : Maps W s.width s.M label

namespace Assignment

def seed (W : Pair r L) : Assignment W (Stage.seed r) where
  label := fun i => if i = 0 then W.left else W.right
  maps := by
    constructor
    · intro x y xy yn
      change y < 2 at yn
      rw [show x = 0 by omega, show y = 1 by omega]
      exact W.ordered
    · intro i p x y hi xy yn val
      change y < 2 at yn
      change p + 1 ≤ x + 1 at val
      rw [show x = 0 by omega, show y = 1 by omega, show p = 0 by omega]
      exact W.initial i hi

variable {s : Stage r}

def named (a : Assignment W s) (x : Nat) : X := a.label (s.pos x)

theorem extend (a : Assignment W s) (tr : ∀ {x y z}, L x y → L y z → L x z)
    (req : Source.Request) : ∃ b : Assignment W (s.next req),
      ∀ x, x < s.width → b.named x = a.named x := by
  by_cases valid : s.Edge req.k req.p req.c req.u
  · rw [Stage.next, dif_pos valid]
    obtain ⟨v, map, fixed⟩ := a.maps.extend tr s.valid valid.2.2.1.2.2
      (s.slot valid.2.2.1.2.1) valid.1 valid.2.2.2
    refine ⟨⟨v,map⟩, fun x hx => ?_⟩
    change v ((s.fire req valid).pos x) = a.label (s.pos x)
    rw [s.pos_old req valid hx, fixed]
  · rw [Stage.next, dif_neg valid]
    exact ⟨a, fun _ _ => rfl⟩

end Assignment

section Limit

variable (W : Pair r L) (tr : ∀ {x y z}, L x y → L y z → L x z)

/-- Choose each finite extension of the preceding labeling, rather than
making independent choices of finite labelings for unrelated stages. -/
noncomputable def labels : (t : Nat) → Assignment W (stage r t)
  | 0 => Assignment.seed W
  | t+1 => Classical.choose ((labels t).extend tr (Source.schedule t))

theorem labels_next {t x : Nat} (hx : x < (stage r t).width) :
    (labels W tr (t+1)).named x = (labels W tr t).named x := by
  rw [labels]
  exact Classical.choose_spec ((labels W tr t).extend tr (Source.schedule t)) x hx

theorem labels_stable {s t x : Nat} (le : s ≤ t) (hx : x < (stage r s).width) :
    (labels W tr t).named x = (labels W tr s).named x := by
  induction le with
  | refl => rfl
  | step le ih =>
    rw [labels_next W tr (Nat.lt_of_lt_of_le hx (width_mono le)), ih]

noncomputable def embedding (x : Point r) : X :=
  (labels W tr (Classical.choose x.born)).named x.name

theorem embedding_at {x : Point r} {t : Nat} (h : x.Alive t) :
    embedding W tr x = (labels W tr t).named x.name := by
  unfold embedding
  rcases Nat.le_total (Classical.choose x.born) t with le | le
  · exact (labels_stable W tr le (Classical.choose_spec x.born)).symm
  · exact labels_stable W tr le h

theorem embedding_left : embedding W tr (left r) = W.left := by
  rw [embedding_at W tr (t := 0) (by change 0 < 2; decide)]
  rfl

theorem embedding_right : embedding W tr (right r) = W.right := by
  rw [embedding_at W tr (t := 0) (by change 1 < 2; decide)]
  rfl

theorem embedding_lt {x y : Point r} (h : lt x y) :
    L (embedding W tr x) (embedding W tr y) := by
  obtain ⟨t, before⟩ := h
  rw [embedding_at W tr (x := x) (t := t) before.1,
    embedding_at W tr (x := y) (t := t) before.2.1]
  exact (labels W tr t).maps.ordered before.2.2 ((stage r t).slot before.2.1)

theorem embedding_rel {k : Nat} {p x y : Point r} (h : rel k p x y) :
    W.rel k (embedding W tr p) (embedding W tr x) (embedding W tr y) := by
  obtain ⟨t, hi, hp, before, val⟩ := h
  rw [embedding_at W tr (x := p) (t := t) hp,
    embedding_at W tr (x := x) (t := t) before.1,
    embedding_at W tr (x := y) (t := t) before.2.1]
  exact (labels W tr t).maps.positive hi before.2.2 ((stage r t).slot before.2.1) val

theorem embedding_iff (irr : ∀ x, ¬ L x x) {x y : Point r} :
    L (embedding W tr x) (embedding W tr y) ↔ lt x y := by
  refine ⟨fun h => ?_, embedding_lt W tr⟩
  rcases lt_total x y with lt | rfl | lt
  · exact lt
  · exact False.elim (irr _ h)
  · exact False.elim (irr _ (tr h (embedding_lt W tr lt)))

theorem embedding_injective (irr : ∀ x, ¬ L x x) :
    Function.Injective (embedding W tr) := by
  intro x y eq
  rcases lt_total x y with lt | eq' | gt
  · have h := embedding_lt W tr lt
    rw [eq] at h
    exact False.elim (irr _ h)
  · exact eq'
  · have h := embedding_lt W tr gt
    rw [eq] at h
    exact False.elim (irr _ h)

end Limit

theorem wellFounded_of_pair (W : Pair r L) (tr : ∀ {x y z}, L x y → L y z → L x z)
    (wf : WellFounded L) : WellFounded (@lt r) :=
  ZeroY.wellFounded_of_relation_map (embedding W tr) (fun h => embedding_lt W tr h) wf

/-- Apply the minimality theorem to the full-input maximum-price
construction. The geometric replay for that construction can now be
used without imposing any extra closure rule on the sparse order. -/
noncomputable def toSource (r : Nat) : Point r → Source.Point r :=
  embedding (Source.pair r) Source.lt_trans

section Source

variable {a b d : Point r}

theorem toSource_lt (h : lt a b) : Source.lt (toSource r a) (toSource r b) :=
  embedding_lt (Source.pair r) Source.lt_trans h

theorem toSource_iff : Source.lt (toSource r a) (toSource r b) ↔ lt a b :=
  embedding_iff (Source.pair r) Source.lt_trans Source.lt_irrefl

theorem toSource_injective (r : Nat) : Function.Injective (toSource r) :=
  embedding_injective (Source.pair r) Source.lt_trans Source.lt_irrefl

theorem toSource_rel (h : rel k d a b) :
    Source.rel k (toSource r d) (toSource r a) (toSource r b) :=
  embedding_rel (Source.pair r) Source.lt_trans h

theorem toSource_left (r : Nat) : toSource r (left r) = Source.left r :=
  embedding_left (Source.pair r) Source.lt_trans

theorem toSource_right (r : Nat) : toSource r (right r) = Source.right r :=
  embedding_right (Source.pair r) Source.lt_trans

end Source

end OneY.PairPTO.Sparse
