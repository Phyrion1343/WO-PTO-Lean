import OneYTruth.Gap.RowRecIndex

/-!
# Locality of the row equation

All inner edges use strictly smaller endpoints. Edges to the current
endpoint must use strictly earlier prices. In a replacement tuple even
the new endpoint is smaller, without any restriction on the new price.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

abbrev State (H : HeadData V) (k r : ℕ) := Index H k r → Axis H → Prop

variable {W Z₀ : State H k r} {s t : Index H k r} {x : Axis H}

def lookup (W : State H k r) : InternalHull.Rel k r (Axis H) :=
  fun p x b => W (encode b (ofLex p).1 (ofLex p).2) x

def Agree (W Z : State H k r) (s : Index H k r) :=
  ∀ t, t < s → ∀ y, W t y ↔ Z t y

def clause (A : Raw (Tests V)) (W : State H k r) (s : Index H k r) (x : Axis H) :=
  letI := numOrder H
  x < s.target ∧ PTO.Fits (key s) x ∧
    InternalHull.Request (DiagramCode.language H A k r) (lookup W) (price s) x s.target

def Valid (A : Raw (Tests V)) (W : State H k r) (t : Index H k r) :=
  ∀ s, s ≤ t → ∀ x, W s x ↔ clause A W s x

theorem Agree.symm (p : Agree W Z₀ s) : Agree Z₀ W s := fun t l x => (p t l x).symm

theorem Valid.restrict (p : Valid A W t) (l : s ≤ t) : Valid A W s :=
  fun _ h => p _ (h.trans l)

theorem Agree.atom (p : Agree W Z₀ s) {q : Key k (Axis H)} {j : Fin r}
    (v : ∀ i, ValidDigit H (q i)) {b : Axis H}
    (l : b < s.target ∨ b = s.target ∧ InternalHull.Price j q < price s) :
    lookup W (InternalHull.Price j q) x b ↔ lookup Z₀ (InternalHull.Price j q) x b := by
  apply p (encode b j q) _ x
  rw [earlier,price,key_encode _ _ v]
  exact l

theorem Agree.holds (p : Agree W Z₀ s) :
    letI := numOrder H
    ∀ {m : Num V} {E : InternalHull.Diagram k r m} {f : Tuple m (Axis H)} {b : Axis H},
      Holds (DiagramCode.language H A k r) (lookup W) E f b →
      (b < s.target ∨ b = s.target ∧ InternalHull.Below E f (price s)) →
      Holds (DiagramCode.language H A k r) (lookup Z₀) E f b := by
  letI := numOrder H
  intro m E f b h l
  have low := TupleCode.below (H := H) (f := f) h.code
  have ub : b ≤ s.target := l.elim LT.lt.le (fun e => e.1.le)
  refine ⟨h.code,h.mono,h.low,fun j u i w e => ?_,fun j u i e => ?_⟩
  · exact (p.atom (DiagramCode.valid low u) (.inl ((h.low w).trans_le ub))).mp
      (h.inner j u i w e)
  exact (p.atom (DiagramCode.valid low u)
    (l.imp_right fun a => ⟨a.1,a.2 j u i e⟩)).mp (h.ends j u i e)

theorem Agree.forward (p : Agree W Z₀ s) (h : clause A W s x) : clause A Z₀ s x := by
  letI := numOrder H
  refine ⟨h.1,h.2.1,fun m E d f t l => ?_⟩
  obtain ⟨g,u,b⟩ := h.2.2 m E d f (p.symm.holds t (.inr ⟨rfl,l⟩)) l
  exact ⟨g,p.holds u (.inl h.1),b⟩

theorem Agree.equiv (p : Agree W Z₀ s) : clause A W s x ↔ clause A Z₀ s x :=
  ⟨p.forward,p.symm.forward⟩

theorem Valid.rows (p : ∀ t, Valid A W t) :
    letI := numOrder H
    ∃ R : InternalHull.Rel k r (Axis H),
      InternalHull.Rows (DiagramCode.language H A k r) R (a H) ∧
      ∀ (j : Fin r) (q : Key k (Axis H)) x y, (∀ i, ValidDigit H (q i)) →
        (R (InternalHull.Price j q) x y ↔ W (encode y j q) x) := by
  letI := numOrder H
  let R : InternalHull.Rel k r (Axis H) := fun u x b =>
    (∀ i, ValidDigit H ((ofLex u).2 i)) ∧ lookup W u x b
  have atom (j : Fin r) (q : Key k (Axis H)) (v : ∀ i, ValidDigit H (q i))
      (x y : Axis H) :
      R (InternalHull.Price j q) x y ↔ lookup W (InternalHull.Price j q) x y :=
    and_iff_right v
  have h (m : Num V) (d : InternalHull.Diagram k r m) (f : Tuple m (Axis H)) (b : Axis H) :
      Holds (DiagramCode.language H A k r) R d f b ↔
      Holds (DiagramCode.language H A k r) (lookup W) d f b := by
    constructor
    · exact fun h => ⟨h.code,h.mono,h.low,fun _ _ _ _ e => (h.inner _ _ _ _ e).2,
        fun _ _ _ e => (h.ends _ _ _ e).2⟩
    intro h
    have v := TupleCode.below (H := H) (f := f) h.code
    exact ⟨h.code,h.mono,h.low,
      fun _ u _ _ e => ⟨DiagramCode.valid v u,h.inner _ _ _ _ e⟩,
      fun _ u _ e => ⟨DiagramCode.valid v u,h.ends _ _ _ e⟩⟩
  refine ⟨R,?_,fun j q x y v => atom _ _ v _ _⟩
  rintro b hb ⟨j,q⟩ x
  by_cases v : ∀ i, ValidDigit H (q i)
  · let s := encode b j q
    refine (atom j q v x b).trans ?_
    change W s x ↔ x < b ∧ PTO.Fits q x ∧
      InternalHull.Request (DiagramCode.language H A k r) R (InternalHull.Price j q) x b
    rw [p s s le_rfl x]
    have e : key s = q := key_encode _ _ v
    unfold clause price
    rw [e]
    simp only [InternalHull.Request,Answer,h]
    rfl
  exact iff_of_false (fun t => v t.1)
    (fun t => v fun i z e => ((t.2.1.2 i z e).trans_lt t.1).trans_le hb)

#print axioms Agree.equiv
#print axioms Valid.rows
end OmegaY.PTO.Gap.Thin.RowRec
