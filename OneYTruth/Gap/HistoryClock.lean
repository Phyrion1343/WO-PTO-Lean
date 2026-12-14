import OneYTruth.Gap.StripBound

/-!
# The three budget levels in the actual internal address order

For positive dimension k+1 only the last ordinal coordinate changes.
The scans use ω²·x + ω·2 and ω²·x + ω·3 in that coordinate. The
final bound uses ω²·(x+1). All products are head collapses and all
comparisons include the nonstandard numbers of the input model.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V) {k : ℕ}

abbrev Index (k : ℕ) := Address (Num V) (O H) (k+1)

@[instance_reducible] noncomputable def indexOrder (k : ℕ) : LinearOrder (Index H k) := by
  letI := numOrder H
  infer_instance

attribute [local instance] indexOrder

def last (x : Index H k) := ofLex (ofLex x).2 (Fin.last k)

def setLast (x : Index H k) (v : O H) : Index H k :=
  toLex ((ofLex x).1,toLex fun i =>
    if i = Fin.last k then v else ofLex (ofLex x).2 i)

theorem last_set (x : Index H k) (v : O H) : last H (setLast H x v) = v := by
  simp [last,setLast]

theorem set_self (x : Index H k) : setLast H x (last H x) = x := by
  apply ofLex.injective
  refine Prod.ext ?_ ?_
  · rfl
  apply ofLex.injective
  funext i
  by_cases h : i = Fin.last k <;> simp [setLast,last,h]

theorem set_lt {x : Index H k} {u v : O H} (h : u < v) :
    setLast H x u < setLast H x v := by
  letI := numOrder H
  refine Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Fin.last k,?_,?_⟩)
  · intro i l
    simp [setLast,l.ne]
  simpa only [setLast,ofLex_toLex,Pi.toLex_apply,if_true] using h

def Prior (x y : Index H k) :=
  ∀ u v, setLast H x u < setLast H y v

def Common (x y : Index H k) :=
  ∀ u, setLast H x u = setLast H y u

theorem compare {x y : Index H k} (l : x < y) :
    Prior H x y ∨ Common H x y ∧ last H x < last H y := by
  letI := numOrder H
  rcases Prod.Lex.lt_iff.mp l with b|⟨e,i,p,g⟩
  · exact .inl fun _ _ => Prod.Lex.lt_iff.mpr (.inl b)
  by_cases eq : i = Fin.last k
  · subst i
    refine .inr ⟨?_,g⟩
    intro u
    apply ofLex.injective
    refine Prod.ext ?_ ?_
    · exact e
    apply ofLex.injective
    funext j
    by_cases a : j = Fin.last k
    · simp [setLast,a]
    simp only [setLast,ofLex_toLex,if_neg a]
    exact p j (lt_of_le_of_ne (Fin.le_last _) a)
  left
  intro u v
  apply Prod.Lex.lt_iff.mpr
  refine .inr ⟨e,i,?_,?_⟩
  · intro j m
    have ne : j ≠ Fin.last k := (m.trans_le (Fin.le_last _)).ne
    simp only [setLast,ofLex_toLex,Pi.toLex_apply,if_neg ne]
    exact p j m
  simp only [setLast,ofLex_toLex,Pi.toLex_apply,if_neg eq]
  exact g

noncomputable def advance (x : Index H k) := setLast H x (next H (last H x))

theorem advance_gt (x : Index H k) : x < advance H x := by
  have m := set_lt H (x := x) (lt_next H (last H x))
  rw [set_self] at m
  exact m

theorem advance_le {x y : Index H k} (h : x < y) : advance H x ≤ y := by
  rcases compare H h with p|⟨e,f⟩
  · have t := p (next H (last H x)) (last H y)
    rw [set_self] at t
    exact t.le
  unfold advance
  rw [e]
  have sm : StrictMono (setLast H y) := fun _ _ m => set_lt H m
  have m := sm.monotone (next_le H f)
  rwa [set_self] at m

noncomputable def twoN := bump H (bump H (zNum H))
noncomputable def threeN := bump H (twoN H)

noncomputable def start (x : Index H k) :=
  setLast H x (refineAt H (last H x) (twoN H) (zNum H))
noncomputable def table (x : Index H k) :=
  setLast H x (refineAt H (last H x) (threeN H) (zNum H))
noncomputable def finish (x : Index H k) :=
  setLast H x (refineAt H (next H (last H x)) (zNum H) (zNum H))

theorem start_lt_table (x : Index H k) : start H x < table H x :=
  set_lt H (refine_lt H (.inr ⟨rfl,.inl (bump_gt H _)⟩))

theorem table_lt_finish (x : Index H k) : table H x < finish H x :=
  set_lt H (refine_lt H (.inl (lt_next H _)))

theorem finish_lt_start {x y : Index H k} (h : x < y) : finish H x < start H y := by
  rcases compare H h with e|⟨e,f⟩
  · exact e _ _
  unfold finish start
  rw [e]
  apply set_lt
  apply refine_lt
  rcases (next_le H f).lt_or_eq with m|m
  · exact .inl m
  have small : cast H (zNum H) < cast H (twoN H) :=
    (show cast H (zNum H) < cast H (bump H (zNum H)) from bump_gt H _).trans
      (show cast H (bump H (zNum H)) < cast H (twoN H) from bump_gt H _)
  exact .inr ⟨m,.inl small⟩


theorem low_grows (x : O H) : x < refineAt H x (twoN H) (zNum H) := by
  have a := (split_grows H x (zNum H)).trans
    (split_grows H (split H x (zNum H)) (zNum H))
  have h : refineAt H x (zNum H) (zNum H) < refineAt H x (bump H (zNum H)) (zNum H) :=
    refine_lt H (.inr ⟨rfl,.inl (bump_gt H _)⟩)
  exact a.trans_lt (h.trans (refine_lt H (.inr ⟨rfl,.inl (bump_gt H _)⟩)))

theorem low_omega (x : O H) : omega H < refineAt H x (twoN H) (zNum H) := by
  have l := split_lt H (x := x) (y := x) (.inr ⟨rfl,bump_gt H (zNum H)⟩)
  have m := split_zero_omega H _ ((zero_le H _).trans_lt l)
  exact m.trans_lt (split_lt H (.inl (split_lt H (.inr ⟨rfl,bump_gt H _⟩))))

theorem before_start (x : Index H k) : x < start H x := by
  have t := set_lt H (x := x) (low_grows H (last H x))
  rw [set_self] at t
  exact t

/-- The represented omega has all coordinates zero except for the last. -/
noncomputable def omegaIndex (k : ℕ) : Index H k :=
  setLast H (toLex (zNum H,toLex fun _ => zero H)) (omega H)

theorem phase_limit {x : Index H k} {u : O H} (y : Index H k)
    (l : y < setLast H x (split H u (zNum H))) :
    advance H y < setLast H x (split H u (zNum H)) := by
  let t := setLast H x (split H u (zNum H))
  have e : last H t = split H u (zNum H) := last_set H _ _
  rcases compare H l with p|⟨p,h⟩
  · have z := p (next H (last H y)) (last H t)
    change advance H y < setLast H t (last H t) at z
    rw [set_self] at z
    exact z
  change last H y < last H t at h
  change advance H y < t
  have s : next H (last H y) < last H t := by
    rw [e] at h ⊢
    exact split_limit H h
  have f := set_lt H (x := t) s
  rw [set_self] at f
  unfold advance
  rw [p]
  exact f

theorem start_open (x y : Index H k) (h : y < start H x) : advance H y < start H x :=
  phase_limit H y h

theorem table_open (x y : Index H k) (h : y < table H x) : advance H y < table H x :=
  phase_limit H y h

theorem finish_open (x y : Index H k) (h : y < finish H x) : advance H y < finish H x :=
  phase_limit H y h


noncomputable def beginIndex (k : ℕ) : Index H k :=
  toLex (zNum H,toLex fun _ => zero H)

theorem begin_le (x : Index H k) : beginIndex H k ≤ x := by
  letI := numOrder H
  apply le_of_not_gt
  intro q
  rcases Prod.Lex.lt_iff.mp q with b|⟨_,i,_,e⟩
  · have y : cast H (ofLex x).1 < cast H (zNum H) := b
    rw [cast_zNum] at y
    exact (zero_le H _).not_gt y
  exact (zero_le H (ofLex (ofLex x).2 i)).not_gt e

theorem omega_before (x : Index H k) : omegaIndex H k < start H x := by
  rcases (begin_le H x).lt_or_eq with l|e
  · rcases compare H l with f|⟨h,_⟩
    · exact f _ _
    change setLast H (beginIndex H k) (omega H) < start H x
    rw [h]
    exact set_lt H (low_omega H _)
  subst x
  exact set_lt H (low_omega H _)

theorem omega_gt_begin (k : ℕ) : beginIndex H k < omegaIndex H k := by
  have m := set_lt H (x := beginIndex H k) (zero_lt_omega H)
  have z : last H (beginIndex H k) = zero H := rfl
  rw [← z,set_self] at m
  exact m

theorem index_trichotomy (x y : Index H k) :
    x < advance H y ↔ x ≤ y := by
  constructor
  · exact fun h => le_of_not_gt fun l => h.not_ge (advance_le H l)
  exact fun h => h.trans_lt (advance_gt H y)

#print axioms finish_lt_start
#print axioms start_open
#print axioms omega_before
end OmegaY.PTO.Gap.Thin.HeadClock
