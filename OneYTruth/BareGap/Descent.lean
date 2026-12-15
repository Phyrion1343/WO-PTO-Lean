import OneYTruth.BareGap.Seam

/-! # Genuine descent of the last label (§2.4)
The bottom of WithBot X represents the empty configuration. There is no
need to put an empty marker in the finite diagrams, or to forbid a cut
at the first column. -/
namespace OneY.PairPTO.Mixed
open Scores
variable {X : Type} [LinearOrder X] {s m n l : ℕ} {D E : Scores}
  {W : Table X s m} {f : ℕ → X} {e : ℕ → ℕ}

theorem Label.prepare (q : Label W n D f) (p : Prepare s n D l E e) :
    ∃ g, Label W l E g ∧ ∀ x, g (e x) = f x := by
  induction p with
  | refl => exact ⟨f,q,fun _ => rfl⟩
  | @step a F e c u k j p cu hu hk pay ih =>
    obtain ⟨g,w,t⟩ := ih
    obtain ⟨v,h⟩ := w.respond cu hu hk pay
    exact ⟨_,w.copy h cu hu hk pay,fun x => (h.old cu _).trans (t x)⟩

theorem Label.truncate (q : Label W n D f) (h : l ≤ n) : Label W l D f := by
  refine ⟨q.ready.truncate h,fun _ _ xy y => q.ordered xy (y.trans_le h),?_⟩
  intro i x y r a hi xy my hr e t
  exact q.edge hi xy (my.trans_le h) hr e ⟨⟨t.1.le,t.1.valid.trans_le h,t.1.score⟩,t.2⟩

def last (f : ℕ → X) (n : ℕ) : WithBot X :=
  if n = 0 then ⊥ else ↑(f (n-1))

theorem Label.round (q : Label W n D f) (p : Round s n D l E) :
    ∃ g, Label W l E g ∧ last g l < last f n := by
  obtain ⟨k,F,e,pre,lt,rfl⟩ := p
  obtain ⟨g,r,eq⟩ := q.prepare pre
  have hn : 0 < n := by
    by_contra! z
    have zero : k = 0 := by
      clear r eq lt
      induction pre with
      | refl => omega
      | step _ _ _ _ _ ih => omega
    omega
  have same : g (k-1) = f (n-1) := by rw [← pre.last hn,eq]
  refine ⟨g,r.truncate lt.le,?_⟩
  rw [last,last,if_neg hn.ne',← same]
  split
  · exact WithBot.bot_lt_coe _
  exact WithBot.coe_lt_coe.mpr (r.ordered (by omega) (by omega))

def Represents (W : Table X s m) (z : ℕ × Scores) (x : WithBot X) :=
  ∃ f, Label W z.1 z.2 f ∧ last f z.1 = x

theorem Represents.move {z y : ℕ × Scores} {x : WithBot X} (q : Represents W z x)
    (p : R s y z) : ∃ b, b < x ∧ Represents W y b := by
  obtain ⟨f,h,rfl⟩ := q
  obtain ⟨g,v,d⟩ := h.round p
  exact ⟨_,d,g,v,rfl⟩

theorem Represents.acc [WellFoundedLT X] {z : ℕ × Scores} {x : WithBot X}
    (q : Represents W z x) : Acc (R s) z := by
  induction x using (wellFounded_lt (α := WithBot X)).induction generalizing z with
  | h x ih =>
    constructor
    intro y p
    obtain ⟨b,d,l⟩ := q.move p
    exact ih b d l

theorem Represents.rank [WellFoundedLT X] {z : ℕ × Scores} {x : WithBot X}
    (q : Represents W z x) :
    q.acc.rank ≤ Ordinal.typein (α := WithBot X) (· < ·) x := by
  induction x using (wellFounded_lt (α := WithBot X)).induction generalizing z with
  | h x ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,p⟩
    obtain ⟨b,d,l⟩ := q.move p
    exact Order.succ_le_iff.mpr ((ih b d l).trans_lt ((Ordinal.typein_lt_typein _).mpr d))

/-- Star has no price restriction on ordinary endpoint templates.
No other reflection operation is used in the issuance of initial labels. -/
structure Star (W : Table X s m) (p E : X) : Prop where
  lt : p < E
  allPrices : ∀ ⦃i r⦄, Allowed s m i r → W.rel i p r p E
  reflect : ∀ (u : ℕ) (f : ℕ → X), Ordered f u → (∀ j, j < u → f j < E) →
    ∃ g : ℕ → X, Ordered g u ∧ (∀ j, j < u → g j < p) ∧
      (∀ j, j < u → f j < p → g j = f j) ∧
      (∀ ⦃i r a l h⦄, Allowed s m i r → a ≤ l → l < h → h < u →
        W.rel i (f a) r (f l) (f h) → W.rel i (g a) r (g l) (g h)) ∧
      (∀ ⦃i r a l⦄, Allowed s m i r → a ≤ l → l < u →
        W.rel i (f a) r (f l) E → W.rel i (g a) r (g l) p)

variable {p v : X}

def Batch (W : Table X s m) (p : X) (l : ℕ) (f : ℕ → X) :=
  Ordered f l ∧ (∀ j, j < l → f j < p) ∧
  (∀ ⦃i r x⦄, Allowed s m i r → x < l → W.rel i (f x) r (f x) p) ∧
  (∀ ⦃i r x y⦄, Allowed s m i r → x < y → y < l → W.rel i (f x) r (f x) (f y))

theorem Star.batch (t : Star W p v) (l : ℕ) : ∃ f, Batch W p l f := by
  induction l with
  | zero =>
    exact ⟨fun _ => p,fun _ _ _ k => by omega,fun _ k => by omega,
      fun _ _ _ _ k => by omega,fun _ _ _ _ _ _ k => by omega⟩
  | succ l ih =>
    obtain ⟨f,o,b,out,inside⟩ := ih
    let h := fun x => if x < l then f x else p
    have earlier {x} (e : x < l) : h x = f x := if_pos e
    have top : h l = p := if_neg (Nat.lt_irrefl _)
    have ho : Ordered h (l+1) := by
      intro x y xy my
      rw [earlier (by omega)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ my) with rfl|lt
      · rw [top]; exact b x xy
      rw [earlier lt]
      exact o xy lt
    have hb : ∀ j, j < l+1 → h j < v := by
      intro j m
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|lt
      · rw [top]; exact t.lt
      rw [earlier lt]
      exact (b j lt).trans t.lt
    obtain ⟨g,q,d,z,i,e⟩ := t.reflect (l+1) h ho hb
    have old {x} (k : x < l) : g x = f x :=
      (z _ (by omega) (by rw [earlier k]; exact b _ k)).trans (earlier k)
    refine ⟨g,q,d,?_,?_⟩
    · intro k r x a hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl|lt
      · exact e a le_rfl hx (by rw [top]; exact t.allPrices a)
      rw [old lt]
      exact out a lt
    intro k r x y a xy hy
    apply i a le_rfl xy hy
    rw [earlier (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with rfl|lt
    · rw [top]; exact out a xy
    rw [earlier lt]
    exact inside a xy lt

theorem Star.initial (t : Star W p v) : ∃ f, Label W m Scores.initial f := by
  obtain ⟨f,o,_,_,b⟩ := t.batch m
  refine ⟨f,of_top (ready_initial s m) o ?_⟩
  intro i x y a hi xy my _ z
  have e : a = x := Nat.succ.inj z.2
  subst a
  exact b ⟨hi,Nat.succ_pos _,fun _ => xy.trans my⟩ xy my

theorem Star.round_bound [WellFoundedLT X] (t : Star W p v) (hs : 0 < s) :
    roundRank hs m < Ordinal.type (α := WithBot X) (· < ·) := by
  obtain ⟨f,h⟩ := t.initial
  have r : Represents W (start m) (last f m) := ⟨_,h,rfl⟩
  exact r.rank.trans_lt (Ordinal.typein_lt_type _ _)

#print axioms Label.round
#print axioms Star.initial
#print axioms Star.round_bound
end OneY.PairPTO.Mixed
