import OneYTruth.Gap.HistoryOrd

/-!
# Identification of the omega address

An arbitrary internal ordinal presented by the address order at
(0,...,0,ω) is the target's actual least inductive set. Each smaller
address is either the first or a successor, including those represented
by externally nonstandard numbers.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  (H : HeadData V) {G : HeadData T} {k : ℕ}

noncomputable def low (k : ℕ) (i : Num V) : Index H k :=
  setLast H (beginIndex H k) (cast H i)

theorem low_zero (k : ℕ) : low H k (zNum H) = beginIndex H k := by
  unfold low
  rw [cast_zNum]
  exact set_self H _

theorem low_succ (k : ℕ) (i : Num V) : low H k (bump H i) = advance H (low H k i) := by
  unfold low advance
  rw [last_set,bump_cast]
  apply ofLex.injective
  refine Prod.ext rfl (ofLex.injective ?_)
  funext j
  by_cases e : j = Fin.last k <;> simp [setLast,e]

theorem low_iff (x : Index H k) : x < omegaIndex H k ↔ ∃ i, x = low H k i := by
  constructor
  · intro h
    rcases compare H h with a|⟨a,l⟩
    · have m := a (last H x) (zero H)
      rw [set_self] at m
      have e : setLast H (omegaIndex H k) (zero H) = beginIndex H k := by
        apply ofLex.injective
        refine Prod.ext rfl (ofLex.injective ?_)
        funext j
        by_cases f : j = Fin.last k <;> simp [omegaIndex,beginIndex,setLast,f]
      rw [e] at m
      exact ((begin_le H x).not_gt m).elim
    rw [omegaIndex,last_set] at l
    let n : Num V := ⟨(obj H (last H x)).val,(H.numbers _).mpr l⟩
    have f : cast H n = last H x := obj_inj H rfl
    refine ⟨n,?_⟩
    unfold low
    rw [f,← set_self H x,a]
    rw [last_set]
    apply ofLex.injective
    refine Prod.ext rfl (ofLex.injective ?_)
    funext j
    by_cases w : j = Fin.last k <;> simp [omegaIndex,beginIndex,setLast,w]
  rintro ⟨n,rfl⟩
  exact set_lt H (num_lt_omega H n)

theorem low_open (x : Index H k) (l : x < omegaIndex H k) :
    advance H x < omegaIndex H k := by
  obtain ⟨i,rfl⟩ := (low_iff H _).mp l
  exact (low_iff H _).mpr ⟨_,(low_succ H _ _).symm⟩

theorem low_pred (x : Index H k) (l : x < omegaIndex H k) :
    x = beginIndex H k ∨ ∃ z, x = advance H z := by
  obtain ⟨i,rfl⟩ := (low_iff H _).mp l
  rcases Val.Bounded.decompose H ((H.numbers _).mp i.property) with e|⟨p,m,s⟩
  · have h : i = zNum H := by
      apply Subtype.ext
      apply Canonical.ext H
      intro z
      exact ⟨fun t => (e _ t).elim,fun t =>
        (empty H ⟨z,H.closed (H.num_old (zNum H)) t⟩ t).elim⟩
    left
    rw [h,low_zero]
  let j : Num V := ⟨p,(H.numbers _).mpr
    (omega_sub H _ ((H.numbers _).mp i.property) _ m)⟩
  have h : i = bump H j := Subtype.ext (Canonical.ext H _ _
    (fun z => (s _).trans ((bump_exists H j).choose_spec z).symm))
  right
  rw [h,low_succ]
  exact ⟨_,rfl⟩

variable {H} (idx : Index H k → W)
  (below : ∀ i z, Mem T z (idx i) ↔ ∃ j, j < i ∧ idx j = z)
include below

theorem zero_vacant : Levels.Vacant T (idx (beginIndex H k)) := by
  intro z m
  obtain ⟨j,l,_⟩ := (below _ _).mp m
  exact (begin_le H j).not_gt l

theorem next_succ (i : Index H k) : Check.Succ T (idx i) (idx (advance H i)) := by
  intro z
  rw [below,below]
  constructor
  · rintro ⟨j,l,rfl⟩
    rcases ((index_trichotomy H _ _).mp l).lt_or_eq with h|h
    · exact .inl ⟨_,h,rfl⟩
    exact .inr (congrArg idx h)
  rintro (⟨j,l,rfl⟩|rfl)
  · exact ⟨_,l.trans (advance_gt H _),rfl⟩
  exact ⟨_,advance_gt H _,rfl⟩

theorem omega_inductive : Head.Inductive T (idx (omegaIndex H k)) := by
  refine ⟨⟨_,(below _ _).mpr ⟨_,omega_gt_begin H k,rfl⟩,zero_vacant idx below⟩,?_⟩
  intro z m
  obtain ⟨i,l,rfl⟩ := (below _ _).mp m
  exact ⟨_,(below _ _).mpr ⟨_,low_open H _ l,rfl⟩,next_succ idx below _⟩

theorem ordinal_at (i : Index H k) : Head.Ord T (idx i) := by
  have tr (j : Index H k) : Head.Trans T (idx j) := by
    intro x m y n
    obtain ⟨u,l,rfl⟩ := (below _ _).mp m
    obtain ⟨v,t,rfl⟩ := (below _ _).mp n
    exact (below _ _).mpr ⟨_,t.trans l,rfl⟩
  refine ⟨tr _,?_⟩
  intro z m
  obtain ⟨j,_,rfl⟩ := (below _ _).mp m
  exact tr _

theorem omega_eq (G : HeadData T) : idx (omegaIndex H k) = G.omega := by
  apply initial_eq G (ordinal_at idx below _) (omega_sub G)
    (G.least.2 _ (omega_inductive idx below))
  intro h
  obtain ⟨x,l,e⟩ := (below _ _).mp h
  rcases low_pred H _ l with rfl|⟨y,rfl⟩
  · obtain ⟨t,m,_⟩ := G.least.1.1
    exact zero_vacant idx below _ (e.symm ▸ m)
  have s := next_succ idx below y
  rw [e] at s
  have t := (s _).mpr (.inr rfl)
  obtain ⟨z,m,q⟩ := G.least.1.2 _ t
  have u := Canonical.ext G _ _ fun v => (q v).trans (s v).symm
  exact irreflexive G _ (u ▸ m)

#print axioms omega_eq
end OmegaY.PTO.Gap.Thin.HeadClock
