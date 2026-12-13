import OneYTruth.ACA.SecondDiagram

/-! Completeness over Henkin structures. The global hypotheses may have
free variables of either sort. Their validity in the term model follows
by finitely many generalizations and the finite support of each formula. -/
namespace OneY.PairPTO.ACA.Second
open Formula Calibration Function

namespace Theory.Diagram
variable {T : Theory} (M : Diagram T)

theorem truth (p : Formula) : M.Has p ↔ p.Real M.symb M.domain M.num M.set := by
  induction p using WellFounded.induction (measure depth).wf with
  | h p ih =>
    cases p with
    | eq x y => exact (@Quotient.eq Nat M.eqv x y).symm
    | rel | mem => exact Iff.rfl
    | neg p =>
      exact (M.has_neg p).trans (not_congr (ih p (Nat.lt_succ_self _)))
    | and p q =>
      exact (M.has_and _ _).trans (and_congr
        (ih p (Nat.lt_succ_of_le (le_max_left _ _)))
        (ih q (Nat.lt_succ_of_le (le_max_right _ _))))
    | ex x p =>
      rw [M.has_ex, Formula.Real]
      have smaller {y : Nat} {q : Formula} (h : Ren (update id x y) id p q) :
          M.Has q ↔ p.Real M.symb M.domain (update M.num x (M.num y)) M.set :=
        (ih q (show q.depth < p.depth + 1 from h.depth_eq ▸ Nat.lt_succ_self _)).trans h.num.symm
      constructor
      · rintro ⟨y,q,h,k⟩
        exact ⟨_,(smaller h).mp k⟩
      · rintro ⟨a,u⟩
        obtain ⟨y,rfl⟩ := M.onto a
        obtain ⟨q,h⟩ := p.ren_exists (update id x y) id
        exact ⟨y,q,h,(smaller h).mpr u⟩
    | exSet x p =>
      rw [M.has_exSet, Formula.Real]
      have smaller {y : Nat} {q : Formula} (h : Ren id (update id x y) p q) :
          M.Has q ↔ p.Real M.symb M.domain M.num (update M.set x (M.set y)) :=
        (ih q (show q.depth < p.depth + 1 from h.depth_eq ▸ Nat.lt_succ_self _)).trans h.set.symm
      constructor
      · rintro ⟨y,q,h,k⟩
        exact ⟨_,M.admits y,(smaller h).mp k⟩
      · rintro ⟨_,⟨y,rfl⟩,u⟩
        obtain ⟨q,h⟩ := p.ren_exists id (update id x y)
        exact ⟨y,q,h,(smaller h).mpr u⟩

private def mix {α : Type} (f g : Nat → α) (n : Nat) : Nat → α :=
  fun i => if i < n then f i else g i

private theorem mix_step {α : Type} (f g : Nat → α) (n : Nat) :
    mix f g (n+1) = update (mix f g n) n (f n) := by
  funext i
  by_cases e : i = n
  · subst i; simp [mix]
  · rw [update_of_ne e]
    simp only [mix, show i < n+1 ↔ i < n by omega]

theorem valid_of_proves (p : Formula) (h : T.proves p) : Valid M.symb M.domain p := by
  intro ρ η hη
  have expand (n : Nat) (q : Formula) (k : T.proves q) :
      q.Real M.symb M.domain (mix ρ M.num n) (mix η M.set n) := by
    induction n generalizing q with
    | zero =>
      have a := (M.truth _).mp (M.contains k)
      rw [show mix ρ M.num 0 = M.num by funext i; simp [mix],
        show mix η M.set 0 = M.set by funext i; simp [mix]]
      exact a
    | succ n ih =>
      have a := ih _ (gen (genSet k n) n)
      rw [real_all] at a
      have u := (real_allSet _ _).mp (a (ρ n)) _ (hη n)
      rw [mix_step, mix_step]
      exact u
  refine ((Ren.identity p).transfer ?_ ?_).mp (expand p.bound p h)
  · exact fun _ m => if_pos (free_lt m)
  · exact fun _ m => if_pos (free_lt m)

end Theory.Diagram

open Theory

theorem complete {base Γ : Set Formula} {wo : Nat.Partrec.Code → Formula} {φ : Formula}
    (h : ∀ {N : Type} [Nonempty N] (W : Nat → N → N → Prop) (D : (N → Prop) → Prop),
      (∃ A, D A) → (∀ p ∈ base, Valid W D p) → (∀ p ∈ Γ, Valid W D p) → Valid W D φ) :
    Derives (calculus base wo) Γ φ := by
  let T := Theory.mk base wo Γ
  by_contra no
  have a : ¬ T.proves φ.neg.neg := by
    intro d
    exact no (prop1 d fun _ k => by simpa using k)
  let start : T.Cond := ⟨φ.neg,a⟩
  obtain ⟨G,m,dir,full⟩ := meet_dense start Cond.settles Cond.dense
  let M : T.Diagram := ⟨G, ⟨_,m⟩,dir,full⟩
  letI : Nonempty M.Dom := ⟨M.num 0⟩
  have valid := h M.symb M.domain ⟨_,M.admits 0⟩
    (fun p hp => M.valid_of_proves p (.base hp))
    (fun p hp => M.valid_of_proves p (.hyp hp))
  have pos := (M.truth _).mpr (valid M.num M.set M.admits)
  exact (M.has_neg _).mp ⟨start,m,le_refl start⟩ pos

theorem derives_iff {base Γ : Set Formula} {wo : Nat.Partrec.Code → Formula} {φ : Formula} :
    Derives (calculus base wo) Γ φ ↔
    ∀ {N : Type} [Nonempty N] (W : Nat → N → N → Prop) (D : (N → Prop) → Prop),
      (∃ A, D A) → (∀ p ∈ base, Valid W D p) → (∀ p ∈ Γ, Valid W D p) → Valid W D φ :=
  ⟨fun d _ _ _ _ _ => sound d, fun h => complete h⟩

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.complete
#print axioms OneY.PairPTO.ACA.Second.derives_iff
