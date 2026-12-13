import OneY.PairPTO.NativeWindow

/-!
# A paid native expansion takes one round of the geometric calculus

The old last column is used repeatedly, in its relocated position. Each
preparation keeps that endpoint and adds exactly one block. A single
proper trim removes it at the end. This includes zero copies.
-/
namespace OneY.PairPTO.Native
open Numeric

/-- Equality of observed entries, including the height on every diagonal. -/
def Agrees (s : Nat) (t : ZeroY.Expr) (D : Scores) : Prop :=
  ∀ {i p y}, i < s → p ≤ y → y < t.values.length → D i p y = scores (word t) i p y

variable {s x c k j i p y : Nat} {t : ZeroY.Expr} {D : Scores}

theorem paid_score (len : t.values.length = x+1)
    (h : BadAt (word t) k j x c)
    (root : findBadRoot t.values t.legal x = some ⟨k,j,c⟩) (N : Nat)
    (hy : y < (expand t N).values.length) :
    scores (word (expand t N)) i p y = score (expandedMountain (word t) h i) p y := by
  have last : x = t.values.length - 1 := by omega
  subst x
  have bound : y < (expandValues t.values t.legal N).length := hy
  by_cases eq : p = y
  · subst p
    rw [scores, score_diag, score_diag]
    exact congrArg Nat.succ (expandValues_height_of_badRoot _ _ N root i bound)
  apply score_ext
  intro q
  rw [scores, score_iff _ eq, score_iff _ eq]
  exact ParentForest.ancestor_prefix_iff _ _ _ (fun _ b =>
    expandValues_parent_of_badRoot _ _ N root i q b) bound

theorem paid_round (h : Agrees s t D) (len : t.values.length = x+1)
    (bad : BadAt (word t) k j x c)
    (root : findBadRoot t.values t.legal x = some ⟨k,j,c⟩) (hk : k < s) (N : Nat) :
    ∃ E, Scores.Round s t.values.length D (expand t N).values.length E ∧
      Agrees s (expand t N) E := by
  have size : (expand t N).values.length = x+Blocks.offset c x N := by
    have last : x = t.values.length - 1 := by omega
    subst x
    change (expandValues t.values t.legal N).length = _
    rw [expandValues_of_badRoot _ _ _ root,reconstructedValues_length]
  obtain ⟨E,e,prep,w⟩ := Blocks.prepare (D := D) bad hk
    (fun {_ _ _} hi py yx => h hi py (by omega)) N
  refine ⟨E,?_,?_⟩
  · rw [len,size]
    exact ⟨_,E,e,prep,Nat.lt_succ_self _,rfl⟩
  · intro i p y hi py hy
    rw [paid_score len bad root N hy]
    exact w.visible hi py (size ▸ hy)

end OneY.PairPTO.Native
#print axioms OneY.PairPTO.Native.paid_round
