import OneYTruth.Gap.RowRecOrder
import OneYTruth.Gap.HullTriangle

/-! # One-digit addresses for a finite sequence of bands
The final digit takes values from the old ordinal axis together with
the marker for a static price. Induction is only for bounded formulas. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

abbrev Addr (H : HeadData V) (r : ℕ) := RowRec.Index H 1 r
abbrev MatrixState (H : HeadData V) (r : ℕ) := RowRec.State H 1 r
abbrev Edges (H : HeadData V) (r : ℕ) := InternalHull.Rel 1 r (Axis H)
abbrev Prices (H : HeadData V) (r : ℕ) := Profile 1 r (Axis H)

variable {s t : Addr H r}

theorem key_lt {q u : Key 1 (Axis H)} : q < u ↔ q 0 < u 0 := by
  constructor
  · rintro ⟨i,_,l⟩
    rwa [Subsingleton.elim i 0] at l
  exact fun l => ⟨0,fun _ h => (Fin.not_lt_zero _ h).elim,l⟩

theorem price_lt : price s < price t ↔
    s.band < t.band ∨ s.band = t.band ∧ s.digits 0 < t.digits 0 := by
  have e := DiagramCode.mark_lt (valid s 0) (key t 0)
  rw [← place_val,← place_val] at e
  change Mem V (place H (restore (s.digits 0))).val
    (place H (restore (t.digits 0))).val ↔ _ at e
  rw [place_restore,place_restore,← Axis.lt_iff] at e
  exact Prod.Lex.lt_iff.trans (or_congr Iff.rfl (and_congr Iff.rfl (key_lt.trans e.symm)))

theorem least_axis {P : Axis H → Prop} (p : Def V {Axis.val} P) (t : ∃ z, P z) :
    ∃ z, P z ∧ ∀ w, w < z → ¬P w := by
  by_cases e : ∃ i : HeadClock.O H, P i.val
  · have h : Def V {HullTriangle.mark} (fun i : HeadClock.O H => P i.val) := by
      apply p.comp Subtype.val
      rintro _ rfl
      exact .inl rfl
    obtain ⟨y,q,m⟩ := HullTriangle.least_ord h e
    exact ⟨_,q,fun w l => m ⟨w,l.trans y.property⟩ l⟩
  obtain ⟨z,q⟩ := t
  exact ⟨z,q,fun w l h => e ⟨⟨w,l.trans_le (le_height H _)⟩,h⟩⟩

theorem minimum {P : Addr H r → Prop} (h : RowRec.Small H P) (t : ∃ s, P s) :
    ∃ s, P s ∧ ∀ u, u < s → ¬P u := by
  have a₀ : Def V {Axis.val} (fun y : Axis H => ∃ s, P s ∧ s.target = y) := by
    refine exIndex ?_
    intro X Γ π m s v
    exact (h v).and (Eval.axis_eq v.target (Eval.axis (m.term (.inl rfl))))
  obtain ⟨b,⟨w,p,e⟩,first⟩ := least_axis a₀ (by obtain ⟨s,p⟩ := t; exact ⟨_,s,p,rfl⟩)
  let I := {j : Fin r | ∃ s, P s ∧ s.target = b ∧ s.band = j}
  have ne : I.Nonempty := ⟨_,w,p,e,rfl⟩
  let j := wellFounded_lt.min I ne
  obtain ⟨w',p',e',f'⟩ := (show j ∈ I from wellFounded_lt.min_mem I ne)
  have a₁ : Def V {Axis.val} (fun y : Axis H =>
      ∃ s, P s ∧ s.target = b ∧ s.band = j ∧ s.digits 0 = y) := by
    refine exIndex ?_
    intro X Γ π m s v
    exact (h v).and ((Eval.axis_eq v.target (Eval.constAxis b)).and
      ((v.band j).and (Eval.axis_eq (v.digits 0) (Eval.axis (m.term (.inl rfl))))))
  obtain ⟨z,⟨s,u,k,l,rfl⟩,last⟩ := least_axis a₁ ⟨_,w',p',e',f',rfl⟩
  refine ⟨s,u,?_⟩
  intro v q t
  rcases earlier.mp q with a|⟨a,c⟩
  · exact first _ (k ▸ a) ⟨v,t,rfl⟩
  rcases price_lt.mp c with f|⟨f,g⟩
  · exact wellFounded_lt.not_lt_min I
      (show v.band ∈ I from ⟨v,t,a.trans k,rfl⟩) (f.trans_le l.le)
  exact last _ g ⟨v,t,a.trans k,f.trans l,rfl⟩

theorem induction {P : Addr H r → Prop} (h : RowRec.Small H P)
    (step : ∀ s, (∀ t, t < s → P t) → P s) (s : Addr H r) : P s := by
  by_contra bad
  obtain ⟨t,c,l⟩ := minimum (P := fun t => ¬P t)
    (fun v => (h v).neg) ⟨s,bad⟩
  exact c (step _ fun i lt => Classical.byContradiction (l i lt))

def Live (d : ℕ) (s : Addr H r) : Prop :=
  (s.band.val < d ∧ s.digits 0 < s.target) ∨ (d ≤ s.band.val ∧ s.digits 0 = a H)

theorem live_small (d : ℕ) : RowRec.Small H (fun s : Addr H r => Live d s) := by
  intro X Γ t v
  exact v.split (P := fun x j => j.val < d ∧ (t x).digits 0 < (t x).target ∨
    d ≤ j.val ∧ (t x).digits 0 = a H) fun j =>
      ((Def.constProp H.height (j.val < d)).and (Eval.axis_lt (v.digits 0) v.target)).or
      ((Def.constProp H.height (d ≤ j.val)).and (Eval.axis_eq (v.digits 0) (Eval.constAxis _)))

#print axioms minimum
#print axioms induction
end OmegaY.PTO.Gap.Thin.Bare.Endpoint
