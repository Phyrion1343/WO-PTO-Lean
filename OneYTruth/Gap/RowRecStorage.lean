import OneYTruth.Gap.RowRecLocal

/-!
# Finite graph records of ordinal edges

The first k+2 entries agree with RowMatrix. A final entry records the
band. Exact membership excludes ambiguous records.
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

def Pack (V : ℕ → U → U → Prop) (A : Raw (Tests V)) (z : U) (f : Fin k → U) :=
  (∀ i, Graph.Entry V z (num A i.val) (f i)) ∧
    ∀ p, Mem V p z → ∃ i, Graph.Pair V p (num A i.val) (f i)

theorem Pack.single {z y : U} {f : Fin k → U}
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Pack V A z f) (n : Fin k) (b : Graph.Entry V z (num A n.val) y) : f n = y := by
  letI := numOrder H
  obtain ⟨w,m,d⟩ := b
  obtain ⟨j,a⟩ := p.2 _ m
  obtain ⟨eq,e⟩ := a.injective d
  obtain rfl : j = n := Fin.ext (h.numerals.injective (Subtype.ext eq))
  exact e

theorem Pack.make {a : U} (C : Levels.History.Closed V a) (f : Fin k → U)
    (e : ∃ z, Mem V z a ∧ ∀ p, ¬Mem V p z)
    (n : ∀ i, Mem V (num A i) a) (l : ∀ i, Mem V (f i) a) :
    ∃ z, Mem V z a ∧ Pack V A z f := by
  induction k with
  | zero =>
    obtain ⟨z,m,b⟩ := e
    exact ⟨z,m,fun i => Fin.elim0 i,fun p l => (b p l).elim⟩
  | succ k ih =>
    obtain ⟨z,m,g,q⟩ := ih (fun i => f i.castSucc) (fun i => l _)
    obtain ⟨p,u,j⟩ := C.pair _ _ (n k) (l (Fin.last k))
    obtain ⟨w,v,o⟩ := C.add _ _ m u
    refine ⟨w,v,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => exact ⟨_,(o _).mpr (.inr rfl),j⟩
      | cast i =>
        obtain ⟨t,b,d⟩ := g i
        exact ⟨t,(o _).mpr (.inl b),d⟩
    intro t b
    rcases (o _).mp b with a|rfl
    · obtain ⟨i,s⟩ := q _ a
      exact ⟨i.castSucc,s⟩
    exact ⟨Fin.last k,j⟩

def fields (A : Raw (Tests V)) (s : Index H k r) (x : Axis H) : Fin (k+3) → U :=
  Fin.snoc (Fin.snoc (Fin.snoc (fun i => (s.digits i).val) x.val) s.target.val) (num A s.band.val)

def Code (A : Raw (Tests V)) (z : U) (s : Index H k r) (x : Axis H) :=
  Pack V A z (fields A s x)

def read (A : Raw (Tests V)) (g : U) : State H k r :=
  fun s x => ∃ z, Mem V z g ∧ Code A z s x

variable {s t : Index H k r} {x y : Axis H} {z : U}

theorem Code.target (c : Code A z s x) : Graph.Entry V z (num A (k+1)) s.target.val := by
  simpa only [fields,Fin.val_castSucc,Fin.val_last,Fin.snoc_castSucc,Fin.snoc_last] using c.1 (Fin.last (k+1)).castSucc

theorem Code.source (c : Code A z s x) : Graph.Entry V z (num A k) x.val := by
  simpa only [fields,Fin.val_castSucc,Fin.val_last,Fin.snoc_castSucc,Fin.snoc_last] using c.1 (Fin.last k).castSucc.castSucc

theorem Code.band (c : Code A z s x) : Graph.Entry V z (num A (k+2)) (num A s.band.val) := by
  simpa only [fields,Fin.val_castSucc,Fin.val_last,Fin.snoc_last] using c.1 (Fin.last (k+2))

theorem Code.digit (c : Code A z s x) (i : Fin k) :
    Graph.Entry V z (num A i.val) (s.digits i).val := by
  simpa only [fields,Fin.val_castSucc,Fin.val_last,Fin.snoc_castSucc] using c.1 i.castSucc.castSucc.castSucc

theorem Code.matching (h : letI := numOrder H; KeyDecode.Numbers A)
    (c : Code A z s x) (j : Fin r) {q : Key k (Axis H)}
    {b : Axis H} (a₀ : Graph.Entry V z (num A k) y.val)
    (a₁ : Graph.Entry V z (num A (k+1)) b.val)
    (a₂ : Graph.Entry V z (num A (k+2)) (num A j.val))
    (d : ∀ i, Graph.Entry V z (num A i.val) (mark H (q i))) :
    s = encode b j q ∧ x = y := by
  letI := numOrder H
  have single (i : Fin (k+3)) (a b : U) (e : Graph.Entry V z (num A i.val) a)
      (l : Graph.Entry V z (num A i.val) b) : a = b :=
    (Pack.single h c i e).symm.trans (Pack.single h c i l)
  have e := Axis.injective (single (Fin.last k).castSucc.castSucc _ _ c.source a₀)
  have f := Axis.injective (single (Fin.last (k+1)).castSucc _ _ c.target a₁)
  have g : s.band = j := Fin.ext (h.numerals.injective
    (Subtype.ext (single (Fin.last (k+2)) _ _ c.band a₂)))
  have w : s.digits = fun i => place H (q i) := by
    funext i
    apply Axis.injective
    rw [place_val]
    exact single i.castSucc.castSucc.castSucc _ _ (c.digit i) (d i)
  refine ⟨?_,e⟩
  cases s with
  | mk a i p =>
    change a = b at f
    change i = j at g
    change p = _ at w
    subst a i p; rfl

theorem Code.unique (h : letI := numOrder H; KeyDecode.Numbers A)
    (c : Code A z s x) (d : Code A z t y) : s = t ∧ x = y := by
  have l := c.matching h t.band (q := key t) d.source d.target d.band (fun i => by
    change Graph.Entry V z _ (mark H (restore (t.digits i)))
    rw [← place_val,place_restore]
    exact d.digit i)
  rwa [encode_key] at l

theorem code_exists (a : U) (C : Levels.History.Closed V a)
    (tr : Head.Trans V a) (w : Mem V H.omega a) (height : Mem V H.height a)
    (A : Raw (Tests V)) (s : Index H k r) (x : Axis H) :
    ∃ z, Mem V z a ∧ Code A z s x := by
  have axis (x : Axis H) : Mem V x.val a :=
    x.prop.elim (tr _ height _) (fun e => e.symm ▸ height)
  have nat (i : ℕ) : Mem V (num A i) a :=
    tr _ w _ ((H.numbers _).mp (Sentence.num A i).property)
  obtain ⟨u,v,l⟩ := H.least.1.1
  refine Pack.make C _ ⟨_,tr _ w _ v,l⟩ nat ?_
  intro i
  unfold fields
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact nat _
  | cast i =>
    rw [Fin.snoc_castSucc]
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact axis _
    | cast i =>
      rw [Fin.snoc_castSucc]
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact axis _
      | cast i => rw [Fin.snoc_castSucc]; exact axis _

#print axioms Code.unique
#print axioms code_exists
end OmegaY.PTO.Gap.Thin.RowRec
