import OneYTruth.ActualWellOrdering
import OneY.PairPTO.Reflection
import Mathlib.SetTheory.Ordinal.Basic

/-!
The order here is the original lexicographic order on generated 1-Y expressions.
Seed index n denotes (1,n+1), so seedRank (r+3) is d_{r+4}.
-/
namespace OneY.PairPTO
open OneY.Numeric
open OneYTruth.WellOrdering (expansion_wellFounded)

instance generatedOrder : IsWellOrder GeneratedExpr GeneratedLt where
  wf := OneYTruth.WellOrdering.generated_strictWellOrder.wellFounded
  trichotomous x y h g := by
    rcases OneYTruth.WellOrdering.generated_strictWellOrder.trichotomy x y with e | a | b
    · exact e
    · exact (h a).elim
    · exact (g b).elim

noncomputable def alpha : Ordinal.{0} := Ordinal.type GeneratedLt
noncomputable def rho (s : GeneratedExpr) : Ordinal.{0} := Ordinal.typein GeneratedLt s

def seedWord (n : Nat) : GeneratedExpr := ⟨.seed n, n, .refl _⟩
noncomputable def seedRank (n : Nat) : Ordinal.{0} := rho (seedWord n)

theorem rho_lt_alpha (s : GeneratedExpr) : rho s < alpha :=
  Ordinal.typein_lt_type GeneratedLt s

theorem rho_lt_iff (s t : GeneratedExpr) :
    rho s < rho t ↔ StrictDescent s.val t.val :=
  (Ordinal.typein_lt_typein GeneratedLt).trans
    (generated_exprLt_iff expansion_wellFounded s t)

theorem below_rho {o : Ordinal.{0}} {s : GeneratedExpr} (h : o < rho s) :
    ∃ t : GeneratedExpr, rho t = o ∧ StrictDescent t.val s.val := by
  obtain ⟨t, rfl⟩ := Ordinal.typein_surj GeneratedLt (h.trans (rho_lt_alpha s))
  exact ⟨t, rfl, (rho_lt_iff t s).mp h⟩

theorem seedRank_strict : StrictMono seedRank := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply (Ordinal.typein_lt_typein GeneratedLt).mpr
  have h := expand_lt (.seed (n+1)) 1 (by simp [ZeroY.Expr.seed])
  rw [expand_seed_succ] at h
  exact h

theorem rho_le_of_path (s t : GeneratedExpr) (p : ExpansionPath t.val s.val) :
    rho s ≤ rho t := by
  rcases p.eq_or_strictDescent with e | h
  · exact le_of_eq (congrArg rho (Subtype.ext e))
  · exact ((rho_lt_iff s t).mpr h).le

theorem alpha_cofinal (offset : Nat) (o : Ordinal.{0}) :
    o < alpha ↔ ∃ n, o < seedRank (n + offset) := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := Ordinal.typein_surj GeneratedLt h
    obtain ⟨i, path⟩ := s.property
    exact ⟨i+1, lt_of_le_of_lt (rho_le_of_path s (seedWord i) path)
      (seedRank_strict (show i < i+1+offset by omega))⟩
  · rintro ⟨n, h⟩
    exact h.trans (rho_lt_alpha (seedWord _))

theorem alpha_lub (offset : Nat) :
    IsLUB (Set.range fun n => seedRank (n+offset)) alpha := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (rho_lt_alpha (seedWord _)).le
  · intro b hb
    exact le_of_forall_lt fun o ho => by
      obtain ⟨n, hn⟩ := (alpha_cofinal offset o).mp ho
      exact lt_of_lt_of_le hn (hb ⟨n, rfl⟩)

private theorem nonempty_source {s t : ZeroY.Expr} (h : StrictDescent t s) :
    s.values ≠ [] := by
  cases h with
  | single h => exact (step_iff_nonempty.mp h).1
  | tail _ h => exact (step_iff_nonempty.mp h).1

/-- Account for the empty expression by using one successor. No minimum
choice of representation and no common labelling of different paths is needed. -/
theorem Pair.rho_bound {X : Type} {lt : X → X → Prop} [IsWellOrder X lt]
    {r : Nat} (W : Pair r lt) (s : GeneratedExpr) (b : X) (h : W.Label s.val b) :
    rho s ≤ Order.succ (Ordinal.typein lt b) := by
  induction b using (IsWellFounded.wf (r := lt)).induction generalizing s with
  | h b ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨t, rfl, path⟩ := below_rho ho
    rw [Order.lt_succ_iff]
    by_cases ht : t.val.values = []
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨_, _, h'⟩ := below_rho hc
      exact (nonempty_source h' ht).elim
    · obtain ⟨a, ha, hrep⟩ := W.descend (fun x y => _root_.trans x y) path h ht
      exact (ih a ha t hrep).trans (Order.succ_le_iff.mpr
        ((Ordinal.typein_lt_typein lt).mpr ha))

/-- Every well-ordered F_r witness bounds the actual (1,r+1) initial segment. -/
theorem Pair.seedRank_le {X : Type} {lt : X → X → Prop} [IsWellOrder X lt]
    {r : Nat} (W : Pair r lt) : seedRank r ≤ Ordinal.type lt :=
  (W.rho_bound (seedWord r) W.right W.seed_label).trans
    (Order.succ_le_iff.mpr (Ordinal.typein_lt_type lt W.right))

end OneY.PairPTO

#print axioms OneY.PairPTO.Pair.seedRank_le
#print axioms OneY.PairPTO.alpha_lub
