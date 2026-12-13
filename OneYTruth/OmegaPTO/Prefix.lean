import OneYTruth.OmegaPTO.Transport

/-! Prefixing one frozen coordinate gives every finite number of
ordered bands. The prefix is included in every application of reflection. -/
namespace OmegaY.PTO
open Keys

universe u v
variable {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y]
  {K r n : Nat}

namespace Prefix
def liftTemplate (j : Fin r) (t : Template K n) : Template (K+1) (r+n) :=
  Fin.cons (some (j.castAdd n)) (relabel t (Fin.natAdd r))

omit [LinearOrder Y] in
theorem lifted (j : Fin r) (t : Template K n) (h : Fin r → X)
    (e : Y → X) (f : Fin n → Y) (d : Fin (r+n) → X)
    (a : ∀ i, d (i.castAdd n) = h i) (b : ∀ i, d (Fin.natAdd r i) = e (f i)) :
    headKey (h j) (mapKey e (eval t f)) = eval (liftTemplate j t) d := by
  rw [map_eval, ← eval_relabel_of_labels t (Fin.natAdd r) (e ∘ f) d b]
  funext i
  cases i using Fin.cases <;> simp [headKey,eval,liftTemplate,a]

structure Segment (W : Bands (K+1) 1 X) (h : Fin r → X) (e : Y → X) where
  hs : StrictMono h
  es : StrictMono e
  gap : ∀ i y, h i < e y
  p : Y
  E : Y
  ep : e p = W.p
  eE : e E = W.E
  fill : ∀ x, (∀ i, h i < x) → x < W.E → ∃ y, e y = x
  upper : ∀ y, e y ≤ W.E

namespace Segment
variable {W : Bands (K+1) 1 X} {h : Fin r → X} {e : Y → X} (s : Segment W h e)

def rel (j : Nat) (q : Key K Y) (x y : Y) : Prop :=
  ∃ l : j < r, Fits q x ∧ W.R 0 (headKey (h ⟨j,l⟩) (mapKey e q)) (e x) (e y)

include s in
theorem shape (j : Fin r) {q : Key K Y} {x} (f : Fits q x) :
    Fits (headKey (h j) (mapKey e q)) (e x) := by
  apply headKey_fits (s.gap j x) _ ((fits_map_iff s.es).mpr f)
  intro i
  cases z : q i with
  | top => simp [mapKey,z]
  | coe y => simpa [mapKey,z] using (s.gap j y).le

def instanceOf : Bands K r Y where
  R := rel (W:=W) (h:=h) (e:=e)
  p := s.p
  E := s.E
  lt := s.es.lt_iff_lt.mp (by rw [s.ep,s.eE]; exact W.lt)
  valid := by
    rintro j q x y ⟨l,f,a⟩
    exact ⟨l,f,s.es.lt_iff_lt.mp (W.valid a).2.2⟩
  weaken := by
    rintro j q t x y ⟨l,_,a⟩ f lt
    exact ⟨l,f,W.weaken a (s.shape _ f)
      ((headKey_mono _).monotone ((mapKey_strict s.es).monotone lt))⟩
  initial := by
    intro j l
    refine ⟨l,high_fits _,?_⟩
    have a := s.shape ⟨j,l⟩ (high_fits (K:=K) s.p)
    rw [s.ep] at a
    rw [s.ep,s.eE]
    exact W.start (by decide) a
  reflect := by
    rintro n f c i q u fs b ⟨l,_,ctrl⟩
    let d := Fin.append h (e ∘ f)
    let k := Fin.natAdd r c
    have ds : StrictMono d := append_strict s.hs (s.es.comp fs) (fun i j => s.gap i (f j))
    have da (a : Fin r) : d (a.castAdd n) = h a := Fin.append_left _ _ _
    have db (a : Fin n) : d (Fin.natAdd r a) = e (f a) := Fin.append_right _ _ _
    have bd (a) : d a < e u := by
      cases a using Fin.addCases with
      | left i => rw [da]; exact s.gap _ _
      | right i => rw [db]; exact s.es (b i)
    rw [← db c] at ctrl
    obtain ⟨d',m,bd',fix,inside,ends⟩ := W.reflect d k ds bd ctrl
    have ha (i : Fin r) : d' (i.castAdd n) = h i :=
      (fix _ (show i.val < r+c.val by omega)).trans (da i)
    have exist (a : Fin n) : ∃ y, e y = d' (Fin.natAdd r a) := by
      apply s.fill
      · intro i
        rw [← ha i]
        exact m (show i.val < r+a.val by omega)
      · exact (bd' _).trans ((bd _).trans_le (s.upper u))
    choose g hg using exist
    have gs : StrictMono g := by
      intro i j ij
      apply s.es.lt_iff_lt.mp
      rw [hg,hg]
      exact m (Nat.add_lt_add_left ij _)
    have hb (i) := (hg i).symm
    refine ⟨g,gs,?_,?_,?_,?_⟩
    · intro a
      apply s.es.lt_iff_lt.mp
      rw [hg,← db c]
      exact bd' _
    · intro a ac
      apply s.es.injective
      exact (hg a).trans ((fix _ (Nat.add_lt_add_left ac r)).trans (db a))
    · rintro j t a z ⟨jl,fit,p⟩
      refine ⟨jl,fits_move fs gs fit,?_⟩
      rw [lifted _ _ _ _ _ _ ha hb,hg,hg]
      rw [lifted _ _ _ _ _ _ da db,← db a,← db z] at p
      exact inside _ _ _ _ p
    · rintro j t a earlier ⟨jl,fit,p⟩
      refine ⟨jl,fits_move fs gs fit,?_⟩
      rw [lifted _ _ _ _ _ _ ha hb,hg,← db c]
      rw [lifted _ _ _ _ _ _ da db,← db a] at p
      apply ends _ _ _ _ p
      right
      refine ⟨rfl,?_⟩
      rw [← lifted _ _ _ _ _ _ da db]
      rcases earlier with lt|⟨rfl,lt⟩
      · exact headKey_lt (s.hs (show (⟨j,jl⟩ : Fin r) < ⟨i,l⟩ from lt)) _ _
      · exact headKey_mono _ (mapKey_strict s.es lt)

end Segment
end Prefix

abbrev Interval (h : Fin r → X) (u : X) := {x : X // (∀ i, h i < x) ∧ x ≤ u}

theorem Bands.prefix (W : Bands (K+1) 1 X) (r : Nat) :
    ∃ h : Fin r → X, Nonempty (Bands K r (Interval h W.E)) := by
  obtain ⟨h,s,b,_,_⟩ := W.complete_prefix r
  let seg : Prefix.Segment W h (fun x : Interval h W.E => x.val) :=
    ⟨s,fun _ _ a => a,fun i x => x.property.1 i,
      ⟨W.p,b,W.lt.le⟩,⟨W.E,fun i => (b i).trans W.lt,le_rfl⟩,rfl,rfl,
      fun x g l => ⟨⟨x,g,l.le⟩,rfl⟩,fun y => y.property.2⟩
  exact ⟨h,⟨seg.instanceOf⟩⟩

theorem prefix_jump (a : HasBands (K+1) 1) (r : Nat) : HasBands K r := by
  obtain ⟨X,o,c,w,⟨W⟩⟩ := a
  obtain ⟨h,b⟩ := W.prefix r
  exact ⟨Interval h W.E,inferInstance,inferInstance,inferInstance,b⟩

end OmegaY.PTO
#print axioms OmegaY.PTO.prefix_jump
