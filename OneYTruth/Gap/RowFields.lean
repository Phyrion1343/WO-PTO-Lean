import OneYTruth.Gap.RowMatrix

/-!
# Bounded separation of first-difference projections

The disagreement argument minimizes one fixed standard key position at
a time. Only the represented rows at the two endpoints are compared.
No set of profiles or well-order of the external tuple space is used.
-/
namespace OmegaY.PTO.Gap.Thin.RowMatrix
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull EdgeCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U : Type} {V : ℕ → U → U → Prop}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}
    {T : Fin r → U} {R : InternalHull.Rel k r (Axis H)}
    {δ : Axis H} {b : U}

def ValidDigit (H : HeadData V) (x : WithTop (Axis H)) :=
  ∀ y : Axis H, x = ↑y → y < a H

theorem read_digit {t : U} (ok : DigitBound H b) (h : Mem V t b) :
    ∃ q : WithTop (Axis H), ValidDigit H q ∧ t = mark H q := by
  rcases (ok t).mp h with l|rfl
  · obtain ⟨x,l,rfl⟩ := ((chart H).old _).mp l
    refine ⟨↑x,?_,rfl⟩
    intro y e
    exact WithTop.coe_injective e ▸ l
  exact ⟨⊤,fun _ eq => (WithTop.coe_ne_top eq.symm).elim,rfl⟩

theorem mem_digit {x : WithTop (Axis H)} (ok : DigitBound H b) (h : ValidDigit H x) :
    Mem V (mark H x) b := by
  apply (ok _).mpr
  cases x with
  | top => exact .inr rfl
  | coe z => exact .inl (h z rfl)

theorem mark_inj {x y : WithTop (Axis H)}
    (hx : ValidDigit H x) (hy : ValidDigit H y) (e : mark H x = mark H y) : x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe v => exact ((hy v rfl).ne (Axis.injective e.symm)).elim
  | coe u =>
    cases y with
    | top => exact ((hx u rfl).ne (Axis.injective e)).elim
    | coe v => exact congrArg (fun t : Axis H => (↑t : WithTop (Axis H))) (Axis.injective e)

def GapTest (j : ℕ) (i : Fin k) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  ∃ τ, Vary (digits k) σ τ V ∧ τ (var i) = τ 0 ∧
    (∀ m : Set.Iio i, τ (var m.val) = τ (sl m.val.val + 3)) ∧
    ∃ u, Mem V u (τ 13) ∧
      ¬(Row k j 12 13 V (update τ 12 u) ↔ Row k j 12 16 V (update τ 12 u))

theorem gap_small (j : ℕ) (i : Fin k) : Small V (GapTest j i V) := by
  have a := ((row_small (V := V) k j 12 13 (by decide) (by decide)).iff
    (row_small k j 12 16 (by decide) (by decide))).neg
  have h := Small.ex (i := 12) (j := 13) (by decide) (by decide) (by decide) a
  have b := Small.all (V := V) (fun m : Set.Iio i =>
    Small.eq (i := var m.val) (j := sl m.val.val+3)
      (by unfold var sl; omega) (by unfold sl; omega))
  exact ((Small.eq (i := var i) (j := 0) (by unfold var sl; omega) (by decide)).and
    (b.and h)).vary (digits k) high

theorem Assigned.up {σ : ℕ → U} (t : Assigned A T σ) {i : ℕ} (h : i < 32) (x : U) :
    Assigned A T (update σ i x) := by
  constructor
  · intro n; rw [update_of_ne (by unfold sl; omega),t.num]
  · intro j; rw [update_of_ne (by unfold sl; omega),t.table]

theorem gap_iff (rep : Represents H A T R)
    (p : Profile k r (Axis H)) (i : Fin k)
    (prev : ∀ j, j < i → ValidDigit H ((ofLex p).2 j))
    (support : ∀ q, Difference R (a H) δ q → ∀ j, ValidDigit H ((ofLex q).2 j))
    (lt : δ < a H) (z : Axis H) (lz : z < a H)
    (σ : ℕ → U) (ass : Assigned A T σ) (ok : DigitBound H (σ 19))
    (hp : ∀ j, j < i → σ (sl j.val + 3) = mark H ((ofLex p).2 j))
    (hδ : σ 13 = δ.val) (ha : σ 16 = H.height) (hz : σ 0 = z.val) :
    GapTest (ofLex p).1.val i V σ ↔ z ∈ project R (a H) δ p i := by
  let j := (ofLex p).1
  have read (τ : ℕ → U) (v : Vary (digits k) σ τ V) (q : Key k (Axis H))
      (low : ∀ m, ValidDigit H (q m)) (e : ∀ m, τ (var m) = mark H (q m)) :
      (∃ u, Mem V u (τ 13) ∧
        ¬(Row k j.val 12 13 V (update τ 12 u) ↔ Row k j.val 12 16 V (update τ 12 u))) ↔
      Difference R (a H) δ (InternalHull.Price j q) := by
    have read' (x : Axis H) (lx : x < δ) :
        (Row k j.val 12 13 V (update τ 12 x.val) ↔ Row k j.val 12 16 V (update τ 12 x.val)) ↔
        (R (InternalHull.Price j q) x δ ↔ R (InternalHull.Price j q) x (a H)) := by
      have d := (ass.vary v).up (i := 12) (by decide) x.val
      have eq (u : Fin k) : update τ 12 x.val (var u) = mark H (q u) := by
        rw [update_of_ne (by unfold var sl; omega),e]
      exact iff_congr
        (read_row d rep j q x δ (lx.trans lt) low _ _ (update_self _ _ _)
          (by rw [update_of_ne (by decide),v.low 13 (by decide),hδ]) eq)
        (read_row d rep j q x (a H) (lx.trans lt) low _ _ (update_self _ _ _)
          (by rw [update_of_ne (by decide),v.low 16 (by decide),ha]; rfl) eq)
    rw [v.low 13 (by decide),hδ]
    constructor
    · rintro ⟨u,hu,no⟩
      obtain ⟨x,_,e⟩ := ((chart H).old _).mp (H.height_ord.1 _ lt _ hu)
      change x.val = u at e
      subst u
      exact ⟨x,hu,(not_congr (read' x hu)).mp no⟩
    rintro ⟨x,l,no⟩
    exact ⟨x.val,l,(not_congr (read' x l)).mpr no⟩
  constructor
  · rintro ⟨τ,v,a0,h,d⟩
    choose q l e using fun m : Fin k =>
      read_digit ok (v.1 (var m) (Finset.mem_image.mpr ⟨m,Finset.mem_univ m,rfl⟩))
    refine ⟨InternalHull.Price j (toLex q),(read τ v (toLex q) l e).mp d,
      ⟨rfl,fun m lm => mark_inj (prev m lm) (l m) ?_⟩,mark_inj (l i) ?_ ?_⟩
    · exact (hp m lm).symm.trans ((v.other m.val 3 (.inr rfl)).symm.trans
        ((h ⟨m,lm⟩).symm.trans (e m)))
    · intro t eq
      exact WithTop.coe_injective eq ▸ lz
    · exact (e i).symm.trans (a0.trans ((v.low 0 (by decide)).trans hz))
  rintro ⟨q,d,b,f⟩
  have l := support q d
  obtain ⟨τ,v,e⟩ := fill σ (fun m => mark H ((ofLex q).2 m))
    (fun m => mem_digit ok (l m))
  refine ⟨τ,v,?_,?_,(read τ v (ofLex q).2 l e).mpr ?_⟩
  · rw [e,f,v.low _ (by decide),hz]
    rfl
  · intro m
    rw [e,← b.2 _ m.property,v.other _ 3 (.inr rfl),hp _ m.property]
  · unfold j
    rw [b.1]
    exact d

theorem fields [LinearOrder (Num V)] {S : InternalHull.Syntax (Num V) (Axis H) k r}
    (rep : Represents H A T R) (rows : InternalHull.Rows S R (a H))
    (δ : Axis H) (lt : δ < a H) : Admits (chart H).sep R δ := by
  intro p i
  have support (q : Profile k r (Axis H)) (d : Difference R (a H) δ q) (m : Fin k) :
      ValidDigit H ((ofLex q).2 m) := d.support rows lt m
  have inside (z : Axis H) (l : z ∈ project R (a H) δ p i) : z < a H := by
    obtain ⟨q,d,_,eq⟩ := l
    exact support q d i _ eq
  by_cases ne : (project R (a H) δ p i).Nonempty
  · obtain ⟨_,q,d,prev,_⟩ := ne
    have before (j : Fin k) (l : j < i) : ValidDigit H ((ofLex p).2 j) := by
      rw [prev.2 j l]
      exact support q d j
    obtain ⟨b,hb⟩ := digit_bound H
    let env := fun n => if n = 13 then δ.val else if n = 19 then b else
      if h : 40 ≤ n ∧ (n-40)/4 < k then mark H ((ofLex p).2 ⟨_,h.2⟩) else H.height
    let σ := setup A T env
    obtain ⟨φ,m,f,spec⟩ := gap_small (V := V) (ofLex p).1.val i
    obtain ⟨u,y⟩ := separate H φ m f σ
    have height : σ 1 = H.height := by simp [σ,setup,env]
    have get (j : Fin k) : σ (sl j.val + 3) = mark H ((ofLex p).2 j) := by
      have he : 40 ≤ sl j.val+3 ∧ (sl j.val+3-40)/4 < k := by unfold sl; omega
      unfold σ setup
      rw [if_neg (by omega),
        if_neg (by unfold sl; omega),dif_neg (by unfold sl; omega)]
      unfold env
      rw [if_neg (by omega),if_neg (by omega),dif_pos he]
      exact congrArg (fun t => mark H ((ofLex p).2 t)) (Fin.ext (by
        change (sl j.val+3-40)/4 = j.val
        unfold sl
        omega))
    have read (z : Axis H) (hz : z < a H) : Mem V z.val u ↔ z ∈ project R (a H) δ p i := by
      rw [y,height,and_iff_right (show Mem V z.val H.height from hz)]
      refine (spec _).trans (gap_iff rep p i before support lt z hz _
        ((assigned A T env).up (by decide : 0 < 32) _) ?_ ?_ ?_ ?_ (update_self _ _ _))
      · simpa only [update_of_ne (by decide : 19 ≠ 0),
          show σ 19 = b by simp [σ,setup,env]] using hb
      · intro j _
        rw [update_of_ne (by unfold sl; omega)]
        exact get j
      · simp [σ,setup,env]
      · simp [σ,setup,env]
    exact ⟨u,fun z => ⟨fun h => ⟨inside _ h,(read z (inside _ h)).mpr h⟩,
      fun ⟨l,e⟩ => (read z l).mp e⟩⟩
  have empty := H.base _ .empty (fun _ => H.height) (fun _ _ => False) (fun _ => trivial)
  simp only [emptyAx,Real,real_all,update_of_ne (by decide : 0 ≠ 1),update_self] at empty
  obtain ⟨b,e⟩ := empty
  refine ⟨b,fun z => iff_of_false (fun t => ne ⟨z,t⟩) ?_⟩
  exact fun h => e z.val h.2

#print axioms gap_iff
#print axioms fields
end OmegaY.PTO.Gap.Thin.RowMatrix
