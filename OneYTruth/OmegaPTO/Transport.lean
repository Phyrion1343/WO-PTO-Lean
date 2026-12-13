import OneYTruth.OmegaPTO.Clique

/-! Transport of admissibility under relabelling, including the top suffix. -/
namespace OmegaY.PTO
open Keys
universe u v
variable {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y] {n K : Nat}

def mapKey (e : X → Y) (q : Key K X) : Key K Y :=
  toLex fun i => WithTop.map e (q i)

omit [LinearOrder X] [LinearOrder Y] in
theorem map_eval (e : X → Y) (t : Template K n) (f : Fin n → X) :
    mapKey e (eval t f) = eval t (e ∘ f) := by
  funext i
  simp only [mapKey,eval,Pi.toLex_apply]
  cases t i <;> rfl

theorem mapKey_strict {e : X → Y} (he : StrictMono e) :
    StrictMono (mapKey (K:=K) e) := by
  rintro a b ⟨i,p,t⟩
  refine ⟨i,fun j l => ?_,he.withTop_map t⟩
  simp only [mapKey,Pi.toLex_apply,p j l]

theorem fits_map_iff {e : X → Y} (he : StrictMono e) {q : Key K X} {x : X} :
    Fits (mapKey e q) (e x) ↔ Fits q x := by
  constructor
  · rintro ⟨m,f⟩
    refine ⟨fun i j l => he.withTop_map.le_iff_le.mp (m l),?_⟩
    intro i a eq
    apply he.le_iff_le.mp
    apply f i
    simp [mapKey,eq]
  · rintro ⟨m,f⟩
    refine ⟨fun i j l => he.withTop_map.monotone (m l),?_⟩
    intro i y e'
    cases a : q i with
    | top => simp [mapKey,a] at e'
    | coe z =>
      simp [mapKey,a] at e'
      exact e' ▸ he.monotone (f i z a)

theorem fits_eval_iff {f : Fin n → X} (s : StrictMono f) (t : Template K n) (i : Fin n) :
    Fits (eval t f) (f i) ↔ Fits (templateKey t) i := by
  change Fits (eval t f) (f i) ↔ Fits (eval t id) i
  rw [← fits_map_iff s,map_eval]
  rfl

theorem fits_move {f : Fin n → X} {g : Fin n → Y} (s : StrictMono f) (a : StrictMono g)
    {t : Template K n} {i : Fin n} (h : Fits (eval t f) (f i)) : Fits (eval t g) (g i) :=
  (fits_eval_iff a _ _).mpr ((fits_eval_iff s _ _).mp h)

def headKey (h : X) (q : Key K X) : Key (K+1) X :=
  toLex (Fin.cons (h : WithTop X) (ofLex q))

theorem headKey_mono (h : X) : StrictMono (headKey (K:=K) h) := by
  rintro a b ⟨i,p,l⟩
  refine ⟨i.succ,?_,by simpa [headKey] using l⟩
  intro j e
  cases j using Fin.cases with
  | zero => simp [headKey]
  | succ j => simpa [headKey] using p j (Fin.succ_lt_succ_iff.mp e)

theorem headKey_lt {h h' : X} (l : h < h') (q t : Key K X) :
    headKey h q < headKey h' t := by
  refine ⟨0,fun j e => (Fin.not_lt_zero j e).elim,by simpa [headKey] using l⟩

theorem headKey_fits {h x : X} {q : Key K X} (l : h < x)
    (a : ∀ i, (h : WithTop X) ≤ q i) (f : Fits q x) : Fits (headKey h q) x := by
  constructor
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact le_rfl
    · simpa [headKey] using a _
    · exact (Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) e)).elim
    · simpa [headKey] using f.1 (Fin.succ_le_succ_iff.mp e)
  · intro i y e
    cases i using Fin.cases with
    | zero => simp [headKey] at e; exact e ▸ l.le
    | succ i => exact f.2 i y (by simpa [headKey] using e)

end OmegaY.PTO
