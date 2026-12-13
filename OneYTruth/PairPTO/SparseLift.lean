import OneYTruth.PairPTO.Uniform

/-!
# Effective embeddings between the canonical sparse linear orders

At each source stage, store an image name in the target for every physical
source position. Wait until the target schedule runs the translated
request, and use the actual target names born then. Extra target points
between image names are harmless. Only positive edges are preserved.
-/
namespace OneY.PairPTO.Sparse.Lift
open Source (Request schedule)
open Price (old old_of_lt old_of_ge old_lt)

variable {r t n c u k θ x y p i : Nat} {M : Prices}
  {A : Stage r} {B : Stage t} {f : Nat → Nat}

/-- Source indices are physical positions, target indices are immutable names. -/
structure Good (r n : Nat) (M : Prices) (B : Stage t) (f : Nat → Nat) : Prop where
  live : ∀ {x}, x < n → f x < B.width
  sorted : ∀ {x y}, x < y → y < n → B.pos (f x) < B.pos (f y)
  atom : ∀ {i p x y}, i < r → x < y → y < n → p + 1 ≤ M i x y →
    B.Edge i (f p) (f x) (f y)

namespace Good

theorem before (h : Good r n M B f) (xy : x < y) (yn : y < n) :
    B.Before (f x) (f y) :=
  ⟨h.live (xy.trans yn), h.live yn, h.sorted xy yn⟩

theorem later {s v : Nat} (h : Good r n M (stage t s) f) (le : s ≤ v) :
    Good r n M (stage t v) f where
  live xn := Nat.lt_of_lt_of_le (h.live xn) (width_mono le)
  sorted xy yn :=
    ((before_iff le (h.live (xy.trans yn)) (h.live yn)).mpr (h.before xy yn)).2.2
  atom hi xy yn pay := edge_mono le (h.atom hi xy yn pay)

end Good

/-- Send a physical control to the corresponding immutable target names. -/
def req (f : Nat → Nat) (k θ c u : Nat) : Request :=
  ⟨k, f θ, f c, f u⟩

def join (B : Stage t) (f : Nat → Nat) (c u x : Nat) : Nat :=
  if x < u then
    if B.pos (f x) < B.pos (f c) then f x
    else B.width + (B.pos (f x) - B.pos (f c))
  else f (x - (u-c))

private theorem join_read (B : Stage t) (f : Nat → Nat) (c k θ : Nat) (xu : x < u) :
    join B f c u x = B.read (req f k θ c u) (f x) := by
  rw [join, if_pos xu]
  rfl

private theorem join_old (w : Good r n M B f) (cu : c < u) (un : u < n) (x : Nat) :
    join B f c u (old c u x) = f x := by
  by_cases xc : x < c
  · rw [old_of_lt xc,join,if_pos (xc.trans cu),if_pos (w.sorted xc (cu.trans un))]
  · rw [old_of_ge (by omega : c ≤ x),join,if_neg (by omega : ¬x+(u-c)<u),
      Nat.add_sub_cancel]

private theorem live_step (w : Good r n M B f) (un : u < n)
    (h : B.Edge k (f θ) (f c) (f u)) (xn : x < n+(u-c)) :
    join B f c u x < (B.fire (req f k θ c u) h).width := by
  by_cases xu : x < u
  · rw [join_read B f c k θ xu]
    exact B.read_lt _ h (w.before xu un)
  · rw [join, if_neg xu]
    exact Nat.lt_of_lt_of_le (w.live (by omega : x-(u-c) < n)) (Nat.le_add_right _ _)

private theorem sorted_step (w : Good r n M B f) (cu : c < u) (un : u < n)
    (h : B.Edge k (f θ) (f c) (f u)) (xy : x < y) (yn : y < n+(u-c)) :
    (B.fire (req f k θ c u) h).pos (join B f c u x) <
      (B.fire (req f k θ c u) h).pos (join B f c u y) := by
  let a := req f k θ c u
  by_cases yu : y < u
  · rw [join_read B f c k θ yu, join_read B f c k θ (xy.trans yu)]
    exact (B.read_before a h (w.before (xy.trans yu) un) (w.before yu un)
      (w.before xy (yu.trans un))).2.2
  have yn' : y-(u-c) < n := by omega
  have yy : old c u (y-(u-c)) = y := by
    rw [old_of_ge (by omega : c ≤ y-(u-c))]
    omega
  have keep (z : Nat) (hz : z < n) :
      (B.fire a h).pos (join B f c u (old c u z)) =
        old (B.pos (f c)) (B.pos (f u)) (B.pos (f z)) := by
    rw [join_old w cu un]
    exact B.pos_old a h (w.live hz)
  have ey := keep _ yn'
  rw [yy] at ey
  rw [ey]
  by_cases xu : x < u
  · rw [join_read B f c k θ xu, B.pos_read a h (w.before xu un)]
    have fy : B.pos (f c) ≤ B.pos (f (y-(u-c))) := by
      rcases Nat.eq_or_lt_of_le (by omega : c ≤ y-(u-c)) with e|l
      · exact (congrArg (fun z => B.pos (f z)) e).le
      · exact (w.sorted l yn').le
    rw [old_of_ge fy]
    have := w.sorted xu un
    omega
  · have xx : old c u (x-(u-c)) = x := by
      rw [old_of_ge (by omega : c ≤ x-(u-c))]
      omega
    have ex := keep (x-(u-c)) (by omega)
    rw [xx] at ex
    rw [ex]
    exact Price.old_strict (w.sorted (by omega) yn')


private theorem retained (w : Good r n M B f)
    (v : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x+1)
    (cu : c < u) (un : u < n) (h : B.Edge k (f θ) (f c) (f u))
    (hi : i < r) (xy : x < y) (yn : y < n) (value : p+1 ≤ Price.liftPrice c u (M i x y)) :
    (B.fire (req f k θ c u) h).Edge i (join B f c u p) (join B f c u (old c u x))
      (join B f c u (old c u y)) := by
  have pos : 0 < M i x y := by
    unfold Price.liftPrice at value
    split at value <;> omega
  obtain ⟨q,e⟩ : ∃ q, M i x y = q+1 := ⟨M i x y - 1, by omega⟩
  have bound := v hi xy yn
  have qn : q < n := by omega
  let a := req f k θ c u
  have h' := B.next_edge a (w.atom hi xy yn (Nat.le_of_eq e.symm))
  have edge : B.Edge a.k a.p a.c a.u := h
  rw [Stage.next,dif_pos edge] at h'
  rw [join_old w cu un, join_old w cu un]
  rw [e, Price.liftPrice_succ] at value
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ value) with eq | l
  · rw [eq, join_old w cu un]
    exact h'
  · have psmall := sorted_step w cu un h l (old_lt qn)
    rw [join_old w cu un] at psmall
    exact ⟨h'.1,live_step w un h (l.trans (old_lt qn)),h'.2.2.1,
      Nat.le_trans (Nat.succ_le_succ psmall.le) h'.2.2.2⟩

theorem Good.fire (w : Good r n M B f)
    (v : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x+1)
    (cu : c < u) (un : u < n) (θn : θ < n) (h : B.Edge k (f θ) (f c) (f u)) :
    Good r (n+(u-c)) (copy M c u k θ) (B.fire (req f k θ c u) h) (join B f c u) := by
  refine ⟨fun xn => live_step w un h xn, fun xy yn => sorted_step w cu un h xy yn, ?_⟩
  intro i p x y hi xy yn edge
  let a := req f k θ c u
  by_cases yu : y < u
  · rw [copy,if_pos yu] at edge
    have yn' := yu.trans un
    have := v hi xy yn'
    have pu : p < u := by omega
    rw [join_read B f c k θ pu, join_read B f c k θ (xy.trans yu),join_read B f c k θ yu]
    exact B.read_edge a h (w.before pu un) (w.before (xy.trans yu) un) (w.before yu un)
      (w.atom hi xy yn' edge)
  rw [copy,if_neg yu] at edge
  have splitMax {a b d : Nat} (h : d ≤ max a b) : d ≤ a ∨ d ≤ b := by omega
  rcases splitMax edge with kept | tmpl
  · split at kept
    · next oldXY =>
      have yy : old c u (y-(u-c)) = y := by
        rw [old_of_ge (by omega : c ≤ y-(u-c))]
        omega
      have yn' : y-(u-c) < n := by omega
      by_cases xc : x < c
      · rw [if_pos xc] at kept
        have oldE := retained w v cu un h hi (by omega : x < y-(u-c)) yn' kept
        rw [yy,old_of_lt xc] at oldE
        exact oldE
      · rw [if_neg xc] at kept
        have oldE := retained w v cu un h hi (by omega : x-(u-c) < y-(u-c)) yn' kept
        have xx : old c u (x-(u-c)) = x := by
          rw [old_of_ge (by omega : c ≤ x-(u-c))]
          omega
        rw [xx,yy] at oldE
        exact oldE
    · omega
  · split at tmpl
    · next ret =>
      obtain ⟨eq,xu⟩ := ret
      subst y
      obtain ⟨cap,pay⟩ := Nat.le_min.mp tmpl
      have px := v hi xu un
      have pu : p < u := by omega
      have allowed : i < k ∨ (i = k ∧ p < θ) := by
        split at cap
        · exact Or.inl (by assumption)
        · split at cap <;> omega
      have cut : join B f c u u = f c := by
        simpa only [Price.old_cut cu] using join_old w cu un c
      rw [join_read B f c k θ pu, join_read B f c k θ xu,cut]
      apply B.read_template a h (w.before pu un) (w.before xu un) (w.atom hi xu un pay)
      rcases allowed with l | ⟨e,l⟩
      · exact Or.inl l
      · exact Or.inr ⟨e, w.before l θn⟩
    · omega


open Source.Schedule (code code_ge split_code)
open Code (Data data pos tab tab_get pos_data enabled enabled_data)

/-- The control is scheduled at a time no earlier than m. -/
def clock (k p c u m : Nat) : Nat := code k (code p (code c (code u m)))

theorem clock_ge (k p c u m : Nat) : m ≤ clock k p c u m :=
  Nat.le_trans (code_ge u m) (Nat.le_trans (code_ge c _)
    (Nat.le_trans (code_ge p _) (code_ge k _)))

theorem clock_schedule (k p c u m : Nat) : schedule (clock k p c u m) = ⟨k,p,c,u⟩ := by
  simp only [clock,schedule,split_code]

abbrev State := Nat × List Nat

def image (v : State) (x : Nat) : Nat := v.2.getD x 0

def Ready (A : Stage r) (t : Nat) (v : State) : Prop :=
  Good r A.width A.M (stage t v.1) (image v)

def readImage (T : Data) (v : State) (c u x : Nat) : Nat :=
  if x < u then
    if pos T (image v x) < pos T (image v c) then image v x
    else T.1 + (pos T (image v x) - pos T (image v c))
  else image v (x-(u-c))

def reflect (t n k θ c u : Nat) (v : State) : State :=
  let m := clock k (image v θ) (image v c) (image v u) v.1
  (m+1,tab (n+(u-c)) (readImage (data (stage t m)) v c u))

def update (r t : Nat) (A : Data) (k p c u : Nat) (v : State) : State :=
  if enabled r A k p c u then reflect t A.1 k (pos A p) (pos A c) (pos A u) v
  else v

theorem Good.congr {g : Nat → Nat} (h : Good r n M B f) (e : ∀ x, x < n → g x = f x)
    (v : ∀ {i x y}, i < r → x < y → y < n → M i x y ≤ x+1) :
    Good r n M B g where
  live := by
    intro x xn
    rw [e _ xn]
    exact h.live xn
  sorted := by
    intro x y xy yn
    rw [e _ (xy.trans yn), e _ yn]
    exact h.sorted xy yn
  atom := by
    intro i p x y hi xy yn pay
    have := v hi xy yn
    rw [e _ (by omega : p < n),e _ (xy.trans yn),e _ yn]
    exact h.atom hi xy yn pay

private theorem image_reflect {v : State} {m : Nat}
    (w : Good r n M (stage t m) (image v))
    (e : clock k (image v θ) (image v c) (image v u) v.1 = m)
    (cu : c < u) (un : u < n) (xn : x < n+(u-c)) :
    image (reflect t n k θ c u v) x = join (stage t m) (image v) c u x := by
  simp only [reflect, e]
  simp only [image,tab_get xn]
  unfold readImage join
  by_cases xu : x < u
  · rw [if_pos xu, if_pos xu, pos_data (w.live (xu.trans un)), pos_data (w.live (cu.trans un))]
    rfl
  · rw [if_neg xu, if_neg xu]

variable {a : Request} {v : State}

private theorem update_fire (e : A.Edge a.k a.p a.c a.u) :
    update r t (data A) a.k a.p a.c a.u v =
      reflect t A.width a.k (A.pos a.p) (A.pos a.c) (A.pos a.u) v := by
  unfold update
  rw [if_pos ((enabled_data a).mpr e),pos_data e.2.1,
    pos_data e.2.2.1.1,pos_data e.2.2.1.2.1]
  rfl

theorem Ready.next (h : Ready A t v) (a : Request) :
    Ready (A.next a) t (update r t (data A) a.k a.p a.c a.u v) ∧
    ∀ x, x < A.width →
      image (update r t (data A) a.k a.p a.c a.u v) ((A.next a).pos x) =
        image v (A.pos x) := by
  by_cases pay : A.Edge a.k a.p a.c a.u
  · rw [update_fire pay,Stage.next,dif_pos pay]
    let θ := A.pos a.p
    let c := A.pos a.c
    let u := A.pos a.u
    let m := clock a.k (image v θ) (image v c) (image v u) v.1
    let b := req (image v) a.k θ c u
    have cu : c < u := pay.2.2.1.2.2
    have un : u < A.width := A.slot pay.2.2.1.2.1
    have θn : θ < A.width := A.slot pay.2.1
    have w : Good r A.width A.M (stage t m) (image v) := Good.later h (clock_ge _ _ _ _ _)
    have ok : (stage t m).Edge b.k b.p b.c b.u := w.atom pay.1 cu un pay.2.2.2
    have sched : schedule m = b := clock_schedule _ _ _ _ _
    have eq (z : Nat) (hz : z < A.width+(u-c)) :
        image (reflect t A.width a.k θ c u v) z = join (stage t m) (image v) c u z :=
      image_reflect w rfl cu un hz
    constructor
    · change Good r (A.width+(u-c)) (copy A.M c u a.k θ) (stage t (m+1))
        (image (reflect t A.width a.k θ c u v))
      rw [stage_fire sched ok]
      exact (w.fire A.valid cu un θn (k := a.k) ok).congr eq (copy_bound A.valid cu un)
    · intro z hz
      rw [A.pos_old a pay hz,eq _ (old_lt (A.slot hz)),join_old w cu un]
  · rw [Stage.next,dif_neg pay,update,if_neg (fun e => pay ((enabled_data a).mp e))]
    exact ⟨h,fun _ _ => rfl⟩


def step (r t j : Nat) (v : State) : State :=
  let a := schedule j
  update r t (data (stage r j)) a.k a.p a.c a.u v

def trace (r t : Nat) : Nat → State
  | 0 => (0,[0,1])
  | j+1 => step r t j (trace r t j)

def label (r t j x : Nat) : Nat :=
  image (trace r t j) ((stage r j).pos x)

def embed (r t x : Nat) : Nat :=
  let j := Source.Code.publicTime x
  image (trace r t j) (pos (data (stage r j)) x)

private theorem initial (le : r ≤ t) : Ready (stage r 0) t (trace r t 0) := by
  have good : Good r 2 Prices.full (Stage.seed t) id := by
    constructor
    · exact fun h => h
    · exact fun h _ => h
    · intro i p x y hi xy yn pay
      change p+1 ≤ x+1 at pay
      exact ⟨hi.trans_le le,by change p < 2; omega,⟨xy.trans yn,yn,xy⟩,pay⟩
  apply good.congr
  · intro x hx
    rcases (by omega : x = 0 ∨ x = 1) with rfl|rfl <;> rfl
  · exact fun _ _ _ => Nat.le_refl _

theorem ready (le : r ≤ t) (j : Nat) : Ready (stage r j) t (trace r t j) := by
  induction j with
  | zero => exact initial le
  | succ j ih => exact (ih.next (schedule j)).1

theorem stable (le : r ≤ t) {z j : Nat} (h : z ≤ j) (hx : x < (stage r z).width) :
    label r t j x = label r t z x := by
  induction h with
  | refl => rfl
  | @step j hj ih =>
    exact ((ready le j).next (schedule j)).2 _ (hx.trans_le (width_mono hj)) |>.trans ih

variable (hr : 0 < r) (le : r ≤ t)
include hr le

theorem embed_at {j : Nat} (hx : x < (stage r j).width) : embed r t x = label r t j x := by
  simp only [embed,pos_data (Code.born hr x)]
  rcases Nat.le_total j (Source.Code.publicTime x) with l|l
  · exact stable le l hx
  · exact (stable le l (Code.born hr x)).symm

theorem embed_lt (h : Code.lt r x y) : Code.lt t (embed r t x) (embed r t y) := by
  obtain ⟨j,hx,hy,l⟩ := (Code.lt_iff hr _ _).mp h
  simp only [Code.name_point] at hx hy l
  rw [embed_at hr le hx,embed_at hr le hy]
  apply (Code.lt_iff (hr.trans_le le) _ _).mpr
  exact ⟨_,Good.before (ready le j) l ((stage r j).slot hy)⟩

theorem embed_positive (h : Code.rel r i p x y) :
    Code.rel t i (embed r t p) (embed r t x) (embed r t y) := by
  obtain ⟨j,hi,hp,⟨hx,hy,l⟩,pay⟩ := (Code.rel_iff hr _ _ _ _).mp h
  simp only [Code.name_point] at hp hx hy l pay
  rw [embed_at hr le hp,embed_at hr le hx,embed_at hr le hy]
  apply (Code.rel_iff (hr.trans_le le) _ _ _ _).mpr
  exact ⟨_,Good.atom (ready le j) hi l ((stage r j).slot hy) pay⟩

theorem embed_iff (x y : Nat) :
    Code.lt t (embed r t x) (embed r t y) ↔ Code.lt r x y := by
  refine ⟨fun h => ?_,embed_lt hr le⟩
  rcases Code.total hr x y with l|rfl|l
  · exact l
  · exact (Code.irrefl (hr.trans_le le) _ h).elim
  · exact (Code.irrefl (hr.trans_le le) _
      (Code.trans (hr.trans_le le) h (embed_lt hr le l))).elim

theorem embed_injective : Function.Injective (embed r t) := by
  intro x y e
  rcases Code.total hr x y with l|e|l
  · have h := embed_lt hr le l
    rw [e] at h
    exact (Code.irrefl (hr.trans_le le) _ h).elim
  · exact e
  · have h := embed_lt hr le l
    rw [e] at h
    exact (Code.irrefl (hr.trans_le le) _ h).elim

def embedding (hr : 0 < r) (le : r ≤ t) : Code.lt r ↪r Code.lt t where
  toFun := embed r t
  inj' := embed_injective hr le
  map_rel_iff' := embed_iff hr le _ _

theorem embed_seed {x : Nat} (h : x < 2) : embed r t x = x := by
  rw [embed_at hr le (j := 0) h]
  rcases (by omega : x = 0 ∨ x = 1) with rfl|rfl <;> rfl

#print axioms embedding
#print axioms embed_positive

end OneY.PairPTO.Sparse.Lift
