import OneYTruth.BareGap.Certify

/-! # The finite cap at the endpoint
Starting with bounded access to the old endpoints and dynamic prices,
append exactly the prescribed standard number of static rows. No
recursion along the model's naturals and no satisfaction relation on
the bare cutoff is used here. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {W : MatrixState H r} {s t : Addr H r} {j : Fin r}

def Static (H : HeadData V) (j : Fin r) : Addr H r := ⟨a H,j,fun _ => a H⟩

def CompleteBelow (d : ℕ) (A : Raw (Tests V)) (W : MatrixState H r) (k : ℕ) :=
  ∀ s, Live d s → s.target < a H ∨ s.band.val < k →
    ∀ x, W s x ↔ clause A (maskRows d W) s x

def Solution (d : ℕ) (A : Raw (Tests V)) (W : MatrixState H r) :=
  ∀ s, Live d s → ∀ x, W s x ↔ clause A (maskRows d W) s x

theorem static_eq (l : Live d s) (e : s.target = a H)
    (k : d ≤ s.band.val) : s = Static H s.band := by
  have h := (l.resolve_left fun p => k.not_gt p.1).2
  have q : s.digits = fun _ => a H := funext fun i => (Subsingleton.elim i 0) ▸ h
  exact congrArg₂ (fun z y => RowRec.Index.mk z s.band y) e q

def advance (d : ℕ) (A : Raw (Tests V)) (j : Fin r) (W : MatrixState H r) :
    MatrixState H r := fun s x =>
  (s = Static H j ∧ clause A (maskRows d W) s x) ∨ (s ≠ Static H j ∧ W s x)

theorem advance_before (l : s < Static H j) (x : Axis H) :
    advance d A j W s x ↔ W s x := by simp [advance,l.ne]

theorem advance_complete (v : d ≤ j.val) (h : CompleteBelow d A W j.val) :
    CompleteBelow d A (advance d A j W) (j.val+1) := by
  intro s live l x
  have e : s ≤ Static H j := by
    rcases l with t|t
    · exact (earlier.mpr (.inl t)).le
    rcases (le_height H s.target).lt_or_eq with p|p
    · exact (earlier.mpr (.inl p)).le
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with m|m
    · exact le_of_eq ((static_eq live p (m.symm ▸ v)).trans
        (congrArg (Static H) (Fin.ext m)))
    exact (earlier.mpr (.inr ⟨p,price_lt.mpr (.inl m)⟩)).le
  have q : Agree (maskRows d (advance d A j W)) (maskRows d W) s :=
    agree fun _ _ lt => advance_before (lt.trans_le e)
  rw [q.equiv]
  rcases e.lt_or_eq with u|rfl
  · rw [advance_before u]
    apply h s live _ x
    rcases earlier.mp u with f|⟨b,g⟩
    · exact .inl f
    rcases price_lt.mp g with f|⟨f,_⟩
    · exact .inr f
    exact (u.ne ((static_eq live b (f.symm ▸ v)).trans
      (congrArg (Static H) f))).elim
  simp [advance]

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem advance_readable (w : Readable H W) (j : Fin r) :
    Readable H (advance d A j W) := by
  intro X Γ Y Δ π m s x v e
  have test := v.eq (Var.const (Static H j))
  exact (test.and (clause_small P D (mask_knows (w := fun _ : Y => W) (Γ := Δ) d (@w Y Δ)) v e)).or
    (test.neg.and (w _ m v e))

theorem complete (w : Readable H W) (base : CompleteBelow d A W d) :
    ∃ Z : MatrixState H r, Readable H Z ∧ Solution d A Z := by
  have stages (k : ℕ) : ∃ Z : MatrixState H r, Readable H Z ∧ CompleteBelow d A Z (d+k) := by
    induction k with
    | zero => exact ⟨W,w,base⟩
    | succ k ih =>
      obtain ⟨Z,h,p⟩ := ih
      by_cases e : d+k < r
      · let i : Fin r := ⟨d+k,e⟩
        exact ⟨_,advance_readable P D h i,advance_complete (j := i) (Nat.le_add_right _ _) p⟩
      exact ⟨Z,h,fun s l _ => p s l (.inr (by omega))⟩
  obtain ⟨Z,h,p⟩ := stages r
  exact ⟨Z,h,fun s l => p s l (.inr (by omega))⟩

omit P D in
theorem slice (w : Readable H W) (s : Addr H r) :
    ∃ u, (∀ y, Mem V y u → Mem V y H.height) ∧
      ∀ x : HeadClock.O H, Mem V x.val.val u ↔ W s x.val := by
  have p : Def V {HullTriangle.mark} (fun x : HeadClock.O H => W s x.val) :=
    w id (Map.refl _) (Var.const s) (Eval.axis (.inl rfl))
  exact p.separate H H.height fun x => x.property

#print axioms complete
#print axioms slice
end OmegaY.PTO.Gap.Thin.Bare.Endpoint
