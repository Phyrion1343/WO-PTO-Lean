import OneYTruth.OmegaPTO.Transport
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod

/-!
# Strengthening finite-band diagrams without enlarging their carrier

Keep the edges that carry all lower full keys, then close at each fixed
key by finite nonempty paths. A reflected diagram only has finitely many
relevant atoms, so all their paths can be witnessed simultaneously.
-/
namespace OmegaY.PTO.Gap
open OmegaY.Keys Relation

universe u
variable {K r n : Nat} {X : Type u} [LinearOrder X]
         {i j : Nat} {q t : Key K X} {x y z : X}

def Strong (W : Bands K r X) : Prop :=
  (∀ ⦃i j : Nat⦄ ⦃q t : Key K X⦄ ⦃x y : X⦄, W.R i q x y → Earlier j t i q →
    Fits t x → W.R j t x y) ∧
  (∀ ⦃i : Nat⦄ ⦃q : Key K X⦄ ⦃x y z : X⦄, W.R i q x y → W.R i q y z → W.R i q x z)

def trim (W : Bands K r X) : Bands K r X where
  R i q x y := W.R i q x y ∧ ∀ j, j < i → W.R j (high K X) x y
  p := W.p
  E := W.E
  lt := W.lt
  valid h := W.valid h.1
  weaken h f l := ⟨W.weaken h.1 f l, h.2⟩
  initial i l := ⟨W.initial i l,fun j h => W.initial j (h.trans l)⟩
  reflect := by
    rintro n f c i q b fs bd ⟨ctrl,_⟩
    obtain ⟨g,gs,gb,fix,inn,ends⟩ := W.reflect f c fs bd ctrl
    refine ⟨g,gs,gb,fix,?_,?_⟩
    · rintro j v a z ⟨e,l⟩
      exact ⟨inn j v a z e,fun p h => inn p (fun _ => none) a z (l p h)⟩
    · rintro j v a lt ⟨e,l⟩
      have ji : j ≤ i := lt.elim (fun h => h.le) (fun h => h.1.le)
      exact ⟨ends j v a lt e,fun p h =>
        ends p (fun _ => none) a (.inl (h.trans_le ji)) (l p h)⟩

theorem trim_lower (W : Bands K r X) (e : (trim W).R i q x y)
    (h : Earlier j t i q) (f : Fits t x) : (trim W).R j t x y := by
  rcases h with ji|⟨rfl,l⟩
  · exact ⟨W.weaken (e.2 j ji) f (le_high _),fun p a => e.2 p (a.trans ji)⟩
  · exact (trim W).weaken e f l.le

theorem fit_later (h : Fits q x) (e : x ≤ y) : Fits q y :=
  ⟨h.1, fun l a b => (h.2 l a b).trans e⟩

variable (W : Bands K r X)
abbrev Path (i : Nat) (q : Key K X) := TransGen (W.R i q)

theorem path_valid (h : Path W i q x y) : i < r ∧ Fits q x ∧ x < y := by
  induction h with
  | single e => exact W.valid e
  | tail _ e ih => exact ⟨ih.1,ih.2.1,ih.2.2.trans (W.valid e).2.2⟩

theorem path_map (h : Path W i q x y) (f : Fits t x)
    (a : ∀ ⦃u v⦄, W.R i q u v → Fits t u → W.R j t u v) :
    Path W j t x y := by
  induction h with
  | single e => exact .single (a e f)
  | tail l e ih => exact ih.tail (a e (fit_later f (path_valid W l).2.2.le))

/-- All vertices except the target. The last edge may be retargeted
whereas internal edges must follow the same renaming on both sides. -/
theorem support (h : Path W i q x y) :
    ∃ s : Finset X, x ∈ s ∧ (∀ v ∈ s, v < y) ∧
      ∀ (m : X → X) (t : Key K X) (b : X),
        (∀ a ∈ s, ∀ v ∈ s, W.R i q a v → W.R i t (m a) (m v)) →
        (∀ a ∈ s, W.R i q a y → W.R i t (m a) b) → Path W i t (m x) b := by
  induction h with
  | single e =>
    refine ⟨{x},by simp,?_,fun m t b _ E => .single (E x (by simp) e)⟩
    simpa using (W.valid e).2.2
  | @tail u v l e ih =>
    obtain ⟨s,xs,small,lift⟩ := ih
    refine ⟨insert u s, Finset.mem_insert_of_mem xs,?_,?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|mem
      · exact (W.valid e).2.2
      · exact (small _ mem).trans (W.valid e).2.2
    · intro m t b I E
      have hu := Finset.mem_insert_self u s
      exact (lift m t (m u)
        (fun a ha z hz => I a (Finset.mem_insert_of_mem ha) z (Finset.mem_insert_of_mem hz))
        (fun a ha => I a (Finset.mem_insert_of_mem ha) u hu)).tail (E u hu e)

/-- A single reflection on a finite subset with an explicitly named map. -/
theorem on_set (s : Finset X) (xs : x ∈ s) (bd : ∀ u ∈ s, u < y)
    (h : W.R i q x y) (f : Fin n → X) (inS : ∀ a, f a ∈ s) :
    ∃ m : X → X, StrictMonoOn m (↑s : Set X) ∧
      (∀ a ∈ s, m a < x) ∧ (∀ a ∈ s, a < x → m a = a) ∧
      (∀ j (v : Template K n) a, a ∈ s → ∀ b ∈ s,
        W.R j (eval v f) a b → W.R j (eval v (m ∘ f)) (m a) (m b)) ∧
      (∀ j (v : Template K n) a, a ∈ s → Earlier j (eval v f) i q →
        W.R j (eval v f) a y → W.R j (eval v (m ∘ f)) (m a) x) := by
  let e := s.orderIsoOfFin rfl
  let p := fun a => (e a).val
  have ps : StrictMono p := fun _ _ l => e.strictMono l
  let d := fun (a : X) => if t : a ∈ s then e.symm ⟨a,t⟩ else e.symm ⟨x,xs⟩
  have inv (a : X) (l : a ∈ s) : p (d a) = a := by simp [d,l,p]
  have paid := h
  rw [← inv x xs] at paid
  obtain ⟨g,gs,gb,fix,ins,ends⟩ := W.reflect p (d x) ps (fun a => bd _ (e a).2) paid
  rw [inv x xs] at gb ends
  have old (v : Template K n) : eval (relabel v (d ∘ f)) p = eval v f :=
    eval_relabel_of_labels v (d ∘ f) f p (fun a => inv _ (inS a))
  refine ⟨g ∘ d,?_,fun a _ => gb _,?_,?_,?_⟩
  · intro a ha b hb l
    exact gs (ps.lt_iff_lt.mp (by rw [inv a ha,inv b hb]; exact l))
  · intro a ha l
    exact (fix _ (ps.lt_iff_lt.mp (by rw [inv a ha,inv x xs]; exact l))).trans (inv a ha)
  · intro j v a ha b hb rel
    have k := ins j (relabel v (d ∘ f)) (d a) (d b)
    rw [old,inv a ha,inv b hb,eval_relabel] at k
    exact k rel
  · intro j v a ha early rel
    have k := ends j (relabel v (d ∘ f)) (d a)
    rw [old,inv a ha,eval_relabel] at k
    exact k early rel

abbrev Request (K r n : Nat) := Fin r × Template K n × Fin n × Option (Fin n)

omit [LinearOrder X] in
def dst (f : Fin n → X) (y : X) (v : Option (Fin n)) := v.elim y f

def Lifts (i : Nat) (q : Key K X) (x y : X) (s : Finset X) : Prop :=
  ∀ (m : X → X) (t : Key K X) (b : X),
    (∀ a ∈ s, ∀ v ∈ s, W.R i q a v → W.R i t (m a) (m v)) →
    (∀ a ∈ s, W.R i q a y → W.R i t (m a) b) → Path W i t (m x) b

theorem gather (f : Fin n → X) (bd : ∀ a, f a < y) :
    ∃ s : Finset X, (∀ a, f a ∈ s) ∧ (∀ u ∈ s, u < y) ∧
      ∀ j (t : Template K n) a (v : Option (Fin n)),
        Path W j (eval t f) (f a) (dst f y v) →
        Lifts W j (eval t f) (f a) (dst f y v) s := by
  classical
  have each (z : Request K r n) :
      ∃ s : Finset X, (∀ u ∈ s, u < y) ∧
        (Path W z.1 (eval z.2.1 f) (f z.2.2.1) (dst f y z.2.2.2) →
         Lifts W z.1 (eval z.2.1 f) (f z.2.2.1) (dst f y z.2.2.2) s) := by
    by_cases h : Path W z.1 (eval z.2.1 f) (f z.2.2.1) (dst f y z.2.2.2)
    · obtain ⟨s,_,l,k⟩ := support W h
      have hi : dst f y z.2.2.2 ≤ y := by
        cases z.2.2.2 with
        | none => exact le_rfl
        | some u => exact (bd u).le
      exact ⟨s,fun u a => (l _ a).trans_le hi,fun _ => k⟩
    exact ⟨∅,by simp,fun e => (h e).elim⟩
  choose slots hslots using each
  let s := Finset.univ.image f ∪ Finset.univ.biUnion slots
  refine ⟨s,fun a => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)),?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact bd a
    obtain ⟨a,_,l⟩ := Finset.mem_biUnion.mp h
    exact (hslots a).1 _ l
  · intro j t a v e m t' b I E
    let z : Request K r n := (⟨j,(path_valid W e).1⟩,t,a,v)
    have sub : slots z ⊆ s := fun u hu =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hu⟩)
    exact (hslots z).2 e m t' b (fun u l w p => I u (sub l) w (sub p))
      (fun u l => E u (sub l))

/-- A copy reflects all *paths* required by the original diagram. -/
structure Copy (f g : Fin n → X) (i : Nat) (q : Key K X) (x y : X) : Prop where
  mono : StrictMono g
  below : ∀ a, g a < x
  freeze : ∀ a, f a < x → g a = f a
  inner : ∀ j (v : Template K n) a b,
    Path W j (eval v f) (f a) (f b) → Path W j (eval v g) (g a) (g b)
  ends : ∀ j (v : Template K n) a, Earlier j (eval v f) i q →
    Path W j (eval v f) (f a) y → Path W j (eval v g) (g a) x

theorem Copy.le {W : Bands K r X} {f g : Fin n → X} (h : Copy W f g i q x y) (a : Fin n) :
    g a ≤ f a := by
  rcases lt_or_ge (f a) x with l|l
  · exact (h.freeze a l).le
  · exact (h.below a).le.trans l

theorem earlier_move {f g : Fin n → X} (l : ∀ a, g a ≤ f a) (v : Template K n)
    (h : Earlier j (eval v f) i q) : Earlier j (eval v g) i q :=
  h.imp_right fun p => ⟨p.1,eval_lt_control v l p.2⟩

theorem step (f : Fin n → X) (fs : StrictMono f) (bd : ∀ a, f a < y)
    (h : W.R i q x y) : ∃ g, Copy W f g i q x y := by
  obtain ⟨s,sub,small,lift⟩ := gather W f bd
  have sup (u) (a : u ∈ s) : u ∈ insert x s := Finset.mem_insert_of_mem a
  have lo : ∀ u ∈ insert x s, u < y := by
    intro u l
    rcases Finset.mem_insert.mp l with rfl|l
    · exact (W.valid h).2.2
    exact small u l
  obtain ⟨m,ms,mb,fix,I,E⟩ := on_set W (insert x s) (Finset.mem_insert_self x s)
    lo h f (fun a => sup _ (sub a))
  refine ⟨m ∘ f,fun _ _ a => ms (sup _ (sub _)) (sup _ (sub _)) (fs a),
    fun a => mb _ (sup _ (sub a)),fun a => fix _ (sup _ (sub a)),?_,?_⟩
  · intro j v a b e
    exact lift j v a (some b) e m (eval v (m ∘ f)) (m (f b))
      (fun u l w k => I j v u (sup _ l) w (sup _ k))
      (fun u l => I j v u (sup _ l) (f b) (sup _ (sub b)))
  · intro j v a l e
    exact lift j v a none e m (eval v (m ∘ f)) x
      (fun u h w k => I j v u (sup _ h) w (sup _ k))
      (fun u h => E j v u (sup _ h) l)

theorem reflect_path (f : Fin n → X) (fs : StrictMono f) (bd : ∀ a, f a < y)
    (h : Path W i q x y) : ∃ g, Copy W f g i q x y := by
  induction h generalizing f with
  | single e => exact step W f fs bd e
  | tail path e ih =>
    obtain ⟨g,one⟩ := step W f fs bd e
    obtain ⟨k,two⟩ := ih g one.mono one.below
    refine ⟨k,two.mono,two.below,?_,?_,?_⟩
    · intro a l
      have fixed := one.freeze a (l.trans (path_valid W path).2.2)
      exact (two.freeze a (fixed.trans_lt l)).trans fixed
    · intro j v a b p
      exact two.inner j v a b (one.inner j v a b p)
    · intro j v a early p
      exact two.ends j v a (earlier_move one.le v early) (one.ends j v a early p)

def close : Bands K r X where
  R := Path W
  p := W.p
  E := W.E
  lt := W.lt
  valid := path_valid W
  weaken := fun h f l => path_map W h f (fun ⦃_ _⦄ e fit => W.weaken e fit l)
  initial i l := .single (W.initial i l)
  reflect := by
    intro n f c i q y fs bd h
    obtain ⟨g,k⟩ := reflect_path W f fs bd h
    exact ⟨g,k.mono,k.below,fun a l => k.freeze a (fs l),k.inner,k.ends⟩

def saturate : Bands K r X := close (trim W)

theorem saturated : Strong (saturate W) := by
  constructor
  · intro i j q t x y h earlier fit
    exact path_map (trim W) h fit (fun ⦃_ _⦄ e f => trim_lower W e earlier f)
  · intro i q x y z a b
    exact TransGen.trans a b

#print axioms saturated

end OmegaY.PTO.Gap
