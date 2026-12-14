import OneYTruth.Gap.DiagramRead

/-!
# Correctness of the finite-diagram table test

The proof only inspects addresses built from the diagram's formal
vertices. Other addresses do not affect the resulting code.
-/
namespace OmegaY.PTO.Gap.Thin.DiagramCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U : Type} {V : ℕ → U → U → Prop} {k r : ℕ}
    {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)} [LinearOrder (Num V)]
    {n : Num V} {f : Tuple n (Axis H)} {g : U} {b : Axis H}
    {σ τ : ℕ → U} {p : Profile k r (Axis H)}

theorem valid (low : Low f (a H)) (t : Form k n) (i : Fin k) :
    ValidDigit H (value t f i) := by
  rw [value,Pi.toLex_apply]
  cases t i with
  | none => exact fun _ e => (WithTop.coe_ne_top e.symm).elim
  | some j =>
    intro x e
    exact WithTop.coe_injective e ▸ low j

theorem value_eq (t : Form k n) (i : Fin k) :
    mark H (value t f i) = (pt f (a H) (t i)).val := by
  rw [value,Pi.toLex_apply]
  cases t i <;> rfl

variable (h : KeyDecode.Numbers A) (dom : Graph.OnDomain V g n.val)
    (graph : ∀ i : Ix n, Graph.Entry V g i.val.val (f i).val)
    (rep : RowMatrix.Represents H A T R) (low : Low f (a H)) (lt : b < a H)
    (j : Fin r) (t : Form k n) (u : Ix n) (v : Option (Ix n))

include h in
theorem band_iff (c : Params H A T n g b (addr A j t u v) τ) (m : Fin r) :
    Band k m.val V τ ↔ m = j := by
  rw [Band,c.address,c.mat.num,num,c.lookup (k+2) _ (Sentence.num A m.val)]
  dsimp only
  rw [band,
    h.numerals.injective.eq_iff,Fin.val_inj]

theorem cut_iff (c : Params H A T n g b (addr A j t u v) τ) :
    Cut k V τ ↔ v = none := by
  rw [Cut,c.address,c.width,c.lookup (k+1) _ n]
  dsimp only
  rw [right]
  cases v with
  | none => exact iff_of_true rfl rfl
  | some x => exact iff_of_false (fun e => x.property.ne e.symm) (by simp)

include dom graph rep low lt in
theorem accept_iff (c : Params H A T n g b (addr A j t u v) τ)
    (e : ∀ i : Fin k, τ (var i) = mark H (value t f i))
    (refEq : ∀ i, τ (ref i) = mark H ((ofLex p).2 i))
    (hb : Band k j.val V τ) :
    accept p j τ ↔
      (v ≠ none ∨ InternalHull.Price j (value t f) < p) ∧
        R (InternalHull.Price j (value t f)) (f u) (pt f b v) := by
  rw [accept,and_iff_right hb,cut_iff j t u v c,earlier_iff _ _ _ (valid low t) _ e refEq]
  refine and_congr Iff.rfl ?_
  have hi : pt f b v < a H := by cases v with
    | none => exact lt
    | some x => exact low x
  have l (x y : U) :=
    (c.up 20 x (.inl rfl)).up 21 y (.inr rfl)
  have endpoints (x y : U) :
      (atSlot k 20 16 V (update (update τ 20 x) 21 y) ∧
        atSlot (k+1) 21 22 V (update (update τ 20 x) 21 y)) ↔
      x = (f u).val ∧ y = (pt f b v).val := by
    rw [atSlot_iff dom graph (l x y) _ _ _ (a H) (l x y).height (some u) (left _ _ _ _ _),
      atSlot_iff dom graph (l x y) _ _ _ b (l x y).cut v (right _ _ _ _ _)]
    simp [pt]
  have row : RowMatrix.Row k j.val 20 21 V (update (update τ 20 (f u).val)
      21 (pt f b v).val) ↔ R (InternalHull.Price j (value t f)) (f u) (pt f b v) := by
    apply read_row (l _ _).mat rep _ _ _ _ (low u) (valid low t)
    · simp
    · simp
    intro i
    rw [update_of_ne (by unfold var sl; omega),update_of_ne (by unfold var sl; omega),e]
  rw [c.height]
  constructor
  · rintro ⟨x,_,y,_,l,r,b⟩
    obtain ⟨rfl,rfl⟩ := (endpoints x y).mp ⟨l,r⟩
    exact row.mp b
  intro w
  obtain ⟨a₀,b₀⟩ := (endpoints _ _).mpr ⟨rfl,rfl⟩
  exact ⟨_,low u,_,hi,a₀,b₀,row.mpr w⟩

include h dom graph rep low lt in
theorem hits_iff (c : Params H A T n g b (addr A j t u v) σ)
    (ok : DigitBound H (σ 19)) (refEq : ∀ i, σ (ref i) = mark H ((ofLex p).2 i)) :
    hits p σ ↔ (v ≠ none ∨ InternalHull.Price j (value t f) < p) ∧
      R (InternalHull.Price j (value t f)) (f u) (pt f b v) := by
  have read (τ : ℕ → U) (d : Vary (digits k) σ τ V) (i : Fin k) :
      atSlot i.val (var i) 16 V τ ↔ τ (var i) = mark H (value t f i) := by
    rw [value_eq]
    exact atSlot_iff dom graph (c.vary d) _ _ _ (a H) (c.vary d).height (t i) (coord _ _ _ _ _ _)
  have endp (τ : ℕ → U) (d : Vary (digits k) σ τ V) (e : ∀ i, τ (var i) = mark H (value t f i)) :=
    accept_iff dom graph rep low lt j t u v (c.vary d) e
      (fun i => (stable d i).trans (refEq i)) ((band_iff h j t u v (c.vary d) j).mpr rfl)
  constructor
  · rintro ⟨τ,d,e,m,b⟩
    obtain rfl := (band_iff h j t u v (c.vary d) m).mp b.1
    exact (endp τ d (fun i => (read τ d i).mp (e i))).mp b
  intro w
  obtain ⟨τ,d,m⟩ := fill σ (fun i => mark H (value t f i)) (fun i => mem_digit ok (valid low t i))
  exact ⟨τ,d,fun i => (read τ d i).mpr (m i),j,(endp τ d m).mpr w⟩

#print axioms hits_iff
end OmegaY.PTO.Gap.Thin.DiagramCode
