import OneYTruth.BareGap.View

/-! Allocation at a top control. A fresh copy of the cut preserves and reflects every incoming full link. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {s : Finset (Dot (r+1) m)} {k : ℕ}
structure Captures (s : Finset (Dot (r+1) m)) (N : ℕ) (x y : Dot (r+1) m) : Prop where
  num : ∀ l j, j < N → ∀ a ∈ s, Bar l j a x → Bar l j a y
  line : ∀ l, ∀ a ∈ s, ∀ b ∈ s, Line l a b x → Line l a b y
  back : ∀ l, ∀ a ∈ s, Line l a a y → Line l a a x

theorem Captures.sub {t : Finset (Dot (r+1) m)} (p : Captures s N x y)
    (l : t ⊆ s) : Captures t N x y :=
  ⟨fun _ _ m _ a => p.num _ _ m _ (l a),fun _ _ a _ b => p.line _ _ (l a) _ (l b),
   fun _ _ a => p.back _ _ (l a)⟩

theorem Captures.paid {p : Grade r m} {z : Dot (r+1) m}
    (b : 3 ≤ N) (t : Captures s N x y) (h : p.In s) (u : z ∈ s) (e : p.Paid N z x) :
    p.Paid N z y := by
  cases p with
  | top => exact ⟨e.1,t.num _ _ e.1 _ u e.2⟩
  | lit => exact ⟨e.1,t.num _ _ (e.1.trans_le (by omega)) _ u e.2⟩
  | pin => exact ⟨e.1,t.line _ _ h _ u e.2⟩

theorem fresh (l : j < i) (ctrl : Bar r i x y)
    (low : ∀ z ∈ s, z < x) (N : ℕ) (ok : j < N) :
    ∃ e, (∀ z ∈ s, z < e) ∧ Bar r j e x ∧ Captures s N x e := by
  have bd : ∀ z ∈ insert x s, z < y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|m
    · exact ctrl.lt
    exact (low _ m).trans ctrl.lt
  obtain ⟨f,d,_,b,_⟩ := bar_exact N bd ctrl
  have add : s ⊆ insert x s := Finset.subset_insert _ _
  have a := Finset.mem_insert_self x s
  have fix (z) (h : z ∈ s) := d.fixed _ (add h) (low _ h)
  refine ⟨f x,fun z hz => (fix z hz).symm.trans_lt (d.mono (add hz) a (low _ hz)),
    b _ _ ok (.inr ⟨rfl,l⟩) _ a (ctrl.less l.le),?_,?_,?_⟩
  · intro i j m z hz e
    simpa only [fix _ hz] using d.num i j m _ (add hz) _ a e
  · intro i z hz r hr e
    simpa only [fix _ hz,fix _ hr] using d.line i _ (add hz) _ (add hr) _ a e
  intro i z hz e
  apply d.back _ _ (add hz) _ a
  rwa [fix _ hz]

structure BatchAt (s : Finset (Dot (r+1) m)) (N : ℕ) (x : Dot (r+1) m)
    (j : ℕ) (f : Fin k → Dot (r+1) m) : Prop where
  mono : StrictMono f
  after : ∀ a ∈ s, ∀ z, a < f z
  toCut : ∀ z, Bar r j (f z) x
  between : ∀ a z, a < z → Bar r j (f a) (f z)
  capture : ∀ z, Captures s N x (f z)

theorem batch (l : j < i) (ctrl : Bar r i x y)
    (low : ∀ z ∈ s, z < x) (N : ℕ) (ok : j < N) (k : ℕ) :
    ∃ f : Fin k → Dot (r+1) m, BatchAt s N x j f := by
  induction k generalizing s with
  | zero =>
    exact ⟨Fin.elim0,fun a => Fin.elim0 a,fun _ _ z => Fin.elim0 z,
      fun z => Fin.elim0 z,fun a => Fin.elim0 a,fun z => Fin.elim0 z⟩
  | succ k ih =>
    obtain ⟨e,after,back,link⟩ := fresh l ctrl low N ok
    have sub := Finset.subset_insert e s
    have below : ∀ a ∈ insert e s, a < x := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|p
      · exact back.lt
      exact low _ p
    obtain ⟨v,h⟩ := ih below
    have ee := Finset.mem_insert_self e s
    let w := Fin.cons (α := fun _ => Dot (r+1) m) e v
    have rest (z : Fin k) : w z.succ = v z := Fin.cons_succ _ _ _
    have rel (a z : Fin (k+1)) (t : a < z) : Bar r j (w a) (w z) := by
      cases z using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ t).elim
      | succ z =>
        rw [rest]
        cases a using Fin.cases with
        | zero => exact (h.capture z).num r j ok _ ee back
        | succ a =>
          rw [rest]
          exact h.between a z (Fin.succ_lt_succ_iff.mp t)
    refine ⟨w,fun a z l => (rel a z l).lt,?_,?_,rel,?_⟩
    · intro a ha z
      cases z using Fin.cases with
      | zero => exact after a ha
      | succ z => exact h.after _ (sub ha) z
    · intro z
      cases z using Fin.cases with
      | zero => exact back
      | succ z => exact h.toCut z
    intro z
    cases z using Fin.cases with
    | zero => exact link
    | succ z => exact (h.capture z).sub sub

end OmegaY.PTO.Gap.Comp.Plane
