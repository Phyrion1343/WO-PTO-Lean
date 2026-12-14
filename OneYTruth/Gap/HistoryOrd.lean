import OneYTruth.Gap.HistorySystem

/-!
# The ordinal represented at a level

The trace of a transitive level on the ordinals is itself an
ordinal. An ordinal born at this level must equal the trace:
a proper initial segment of a set ordinal belongs to it.
All least differences are taken by bounded separation.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Levels.History Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} (G : HeadData T) {k : ℕ} {a b x y z : W}

include G in
theorem minDiff (ne : ∃ z, Mem T z a ∧ ¬Mem T z b) :
    ∃ z, Mem T z a ∧ ¬Mem T z b ∧ ∀ t, Mem T t z → Mem T t a → Mem T t b := by
  let σ := update (fun _ : ℕ => a) 3 b
  have r : ∀ t, EdgeCode.Sat T (.neg (bel 0 3)) (update σ 0 t) ↔ ¬Mem T t b := by
    simp [EdgeCode.Sat,Real,bel,σ,Mem]
  obtain ⟨t,m,n,l⟩ := Canonical.minimum G _ (.neg (.mem 0 3)) (by simp [bel,free]) σ
    (fun z => ¬Mem T z b) r (by simpa [σ] using ne)
  exact ⟨_,m,n,fun _ h e => not_not.mp (l _ h e)⟩

private theorem lower (ord : Head.Trans T x)
    (bad : Incomp T x y) (l : Mem T z x) (no : ¬Incomp T z y) : Mem T z y := by
  by_contra e
  exact no ⟨e,fun h => bad.2.2 (h ▸ l),fun t => bad.2.2 (ord z l y t)⟩

/- Trichotomy also applies above the old height, provided the two
objects being compared are elements of a given ordinal. -/
include G in
theorem compareIn (o : Head.Ord T a) (hx : Mem T x a) (hy : Mem T y a)
    (l : ¬ Mem T x y) (r : ¬ Mem T y x) : x = y := by
  by_contra ne
  let p := bounded 3 1 (incomparable 0 3)
  have sm : Matrix true p := .bd _ _ (by decide) (inc_small _ _)
  have fr : ¬ p.free false 2 := by simp [p,bounded,incomparable,bel,free]
  let bad := fun i => ∃ j, Mem T j a ∧ Incomp T i j
  have read (i : W) : p.Real T (fun _ => True) (update (fun _ => a) 0 i)
      (fun _ _ => False) ↔ bad i := by
    simp (disch := decide) only [p,bad,Incomp,incomparable,bounded,bel,Real,Mem,Ne,
      update_self,update_of_ne]
  obtain ⟨u,hu,err,mu⟩ := Canonical.minimum G p sm fr (fun _ => a) bad read
    ⟨x,hx,y,hy,l,ne,r⟩
  let σ := update (fun _ : ℕ => a) 3 u
  have fresh : ¬ (incomparable 3 0).free false 2 := by simp [incomparable,bel,free]
  have spec (j : W) : (incomparable 3 0).Real T (fun _ => True) (update σ 0 j)
      (fun _ _ => False) ↔ Incomp T u j := by
    simp (disch := decide) only [σ,Incomp,incomparable,bel,Real,Mem,Ne,update_self,update_of_ne]
  obtain ⟨b,hb,e,mb⟩ := Canonical.minimum G _ (inc_small _ _) fresh σ (Incomp T u) spec
    (by simpa [σ] using err)
  have l' : Mem T b a := by simpa [σ] using hb
  have eq : u = b := by
    apply Canonical.ext G
    intro z
    constructor
    · intro m
      exact lower (o.2 u hu) e m (fun t =>
        mu z m (o.1 u hu z m) ⟨b,l',t⟩)
    · intro m
      have small : Mem T z (σ 1) := o.1 b hb z m
      exact lower (o.2 b l') ⟨e.2.2,Ne.symm e.2.1,e.1⟩ m
        (fun t => mb z m small ⟨t.2.2,Ne.symm t.2.1,t.1⟩)
  exact e.2.1 eq

include G in
theorem initial_eq (o : Head.Ord T a) (tr : Head.Trans T b)
    (sub : ∀ z, Mem T z b → Mem T z a) (out : ¬Mem T b a) : a = b := by
  by_cases d : ∃ z, Mem T z a ∧ ¬Mem T z b
  · obtain ⟨z,m,n,l⟩ := minDiff G d
    have e : z = b := by
      apply Canonical.ext G
      intro u
      refine ⟨fun h => l _ h (o.1 _ m _ h),?_⟩
      intro h
      by_contra q
      have ee := compareIn G o (sub u h) m q (fun s => n (tr _ h _ s))
      exact n (ee ▸ h)
    exact (out (e ▸ m)).elim
  exact Canonical.ext G _ _ fun z => ⟨fun h => by_contradiction fun n => d ⟨z,h,n⟩,sub z⟩

def Trace (T : ℕ → W → W → Prop) (a b : W) :=
  ∀ z, Mem T z b ↔ Mem T z a ∧ Head.Ord T z

theorem Trace.ord (tr : Head.Trans T a) (h : Trace T a b) : Head.Ord T b := by
  refine ⟨?_,fun _ m => ((h _).mp m).2.1⟩
  intro z m y n
  obtain ⟨l,o⟩ := (h z).mp m
  exact (h _).mpr ⟨tr _ l _ n,PairLex.member_ord o n⟩

include G in
theorem Trace.out (tr : Head.Trans T a) (h : Trace T a b) : ¬Mem T b a :=
  fun m => irreflexive G b ((h b).mpr ⟨m,h.ord tr⟩)

include G in
theorem Trace.born (tr : Head.Trans T a) (h : Trace T a b) (o : Head.Ord T x)
    (sub : ∀ z, Mem T z x → Mem T z a) (out : ¬Mem T x a) : b = x :=
  initial_eq G (h.ord tr) o.1 (fun _ m => (h _).mpr ⟨sub _ m,PairLex.member_ord o m⟩)
    (fun n => out ((h _).mp n).1)

private theorem transM (x : ℕ) : Matrix false (transSet x) :=
  .neg (.exists' _ rfl (.neg (.neg (.both (.mem _ _)
    (.neg (.neg (.exists' _ rfl (.neg (.neg (.both (.mem _ _) (.neg (.mem _ _))))))))))))

private theorem ordM : Matrix false (ordSet 0) :=
  .both (transM _) (.neg (.exists' _ rfl (.neg (.neg (.both (.mem _ _) (.neg (transM _)))))))

theorem trace_exists (s : Step T a b) (ma : Mem T a b) :
    ∃ t, Mem T t b ∧ Trace T a t := by
  by_cases h : ∃ x, Mem T x a
  · obtain ⟨x,m⟩ := h
    obtain ⟨t,y,d⟩ := s.one ⟨x,m⟩ ordM
    refine ⟨t,y,fun z => ?_⟩
    rw [d]
    have f (u : Parse.Inside T a) :
        EdgeCode.Sat (Parse.inner T a) (ordSet 0) (Truth.singletonEnv u ⟨x,m⟩) ↔
          Head.Ord T u.val := by
      rw [EdgeCode.Sat,Head.ord_real _ (by decide) (by decide) (by decide)]
      simp only [Truth.singletonEnv,update_of_ne (show 0 ≠ (8 : ℕ) by decide)]
      have trans (v : Parse.Inside T a) :
          Head.Trans (Parse.inner T a) v ↔ Head.Trans T v.val :=
        ⟨fun q i l j r => q ⟨i,s.tr _ v.property _ l⟩ l
            ⟨j,s.tr _ (s.tr _ v.property _ l) _ r⟩ r,
          fun q i l j r => q _ l _ r⟩
      exact and_congr (trans u)
        ⟨fun q i l => (trans ⟨i,s.tr _ u.property _ l⟩).mp (q _ l),
         fun q i l => (trans _).mpr (q _ l)⟩
    exact ⟨fun ⟨u,e,r⟩ => e ▸ And.intro u.property ((f u).mp r),
      fun ⟨l,r⟩ => ⟨⟨z,l⟩,rfl,(f _).mpr r⟩⟩
  exact ⟨a,ma,fun z => ⟨fun m => (h ⟨_,m⟩).elim,And.left⟩⟩

#print axioms Trace.born
#print axioms trace_exists
end OmegaY.PTO.Gap.Thin.HeadClock
