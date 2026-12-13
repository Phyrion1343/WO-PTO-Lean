import OneYTruth.PairPTO.Full
import OneYTruth.PairPTO.Epsilon
import OneY.PairPTO.SparseCode
import OneY.PairPTO.SparseEmbedding
import OneY.PairPTO.Restriction

/-!
# The minimal order of the original finite reflection principle

The sparse construction and its executable presentation agree on the
order of every two names. Neither heights nor payment mechanics of
geometric tables occur in the definition of the sparse order.
-/
namespace OneY.PairPTO
open Ordinal

instance sparseOrder (r : Nat) : IsWellOrder (Sparse.Point r) Sparse.lt where
  wf := Sparse.wellFounded_of_pair (Source.pair r) Source.lt_trans (sourceOrder r).wf
  trichotomous a b h g := by
    rcases Sparse.lt_total a b with l | e | l
    · exact (h l).elim
    · exact e
    · exact (g l).elim

noncomputable def kappa (r : Nat) : Ordinal.{0} := Ordinal.type (@Sparse.lt r)

theorem kappa_minimal {r : Nat} {X : Type} {L : X → X → Prop}
    [IsWellOrder X L] (W : Pair r L) : kappa r ≤ Ordinal.type L := by
  have tr : ∀ {a b c}, L a b → L b c → L a c := fun h g => _root_.trans h g
  have irr : ∀ a, ¬L a a := fun a h => (IsWellFounded.wf (r := L)).asymmetric a a h h
  let e : (@Sparse.lt r) ↪r L :=
    ⟨⟨Sparse.embedding W tr, Sparse.embedding_injective W tr irr⟩, Sparse.embedding_iff W tr irr⟩
  exact e.ordinal_type_le

theorem kappa_bounds (r : Nat) :
    seedRank r ≤ kappa r ∧ kappa r < seedRank (r+3) :=
  ⟨(Sparse.pair r).seedRank_le,
    lt_of_le_of_lt (kappa_minimal (Source.pair r)) (fullType_bounds r).2⟩

theorem fragment_separation (r : Nat) :
    epsilonAbove (kappa r) < kappa (r+1) := by
  let W := Sparse.pair (r+1)
  obtain ⟨a,ha,⟨U⟩⟩ := W.restriction Sparse.lt_trans
  have small : kappa r ≤ typein Sparse.lt a := by
    change Pair r (Subrel Sparse.lt (fun x => Sparse.lt x a)) at U
    exact kappa_minimal U
  have lt := lt_of_le_of_lt small ((typein_lt_typein Sparse.lt).mpr ha)
  exact lt_of_le_of_lt (epsilonAbove_le lt (W.fixed (W.initial r (Nat.lt_succ_self _))))
    (typein_lt_type Sparse.lt W.left)

theorem kappa_lub : IsLUB (Set.range fun n => kappa (n+1)) alpha := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (kappa_bounds _).2.le.trans (rho_lt_alpha (seedWord _)).le
  · intro o ub
    apply (alpha_lub 1).2
    rintro _ ⟨n,rfl⟩
    exact (kappa_bounds _).1.trans (ub ⟨n,rfl⟩)

/-- Closing each separate fragment under the next epsilon point leaves
the external supremum unchanged. -/
theorem epsilon_lub : IsLUB (Set.range fun n => epsilonAbove (kappa (n+1))) alpha := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (fragment_separation (n+1)).le.trans (kappa_lub.1 ⟨n+1,rfl⟩)
  · intro o ub
    apply kappa_lub.2
    rintro _ ⟨n,rfl⟩
    exact (epsilonAbove_lt _).le.trans (ub ⟨n,rfl⟩)

instance codeOrder (n : Nat) : IsWellOrder Nat (Sparse.Code.lt (n+1)) where
  wf := (Sparse.Code.wellFounded_iff (Nat.zero_lt_succ n)).mpr (sparseOrder _).wf
  trichotomous a b h g := by
    rcases Sparse.Code.total (Nat.zero_lt_succ n) a b with l | e | l
    · exact (h l).elim
    · exact e
    · exact (g l).elim

theorem code_type (n : Nat) : Ordinal.type (Sparse.Code.lt (n+1)) = kappa (n+1) := by
  let p := Nat.zero_lt_succ n
  exact Ordinal.type_eq.mpr ⟨⟨⟨Sparse.Code.point p,Sparse.Point.name,
    Sparse.Code.name_point p,Sparse.Code.point_name p⟩, (Sparse.Code.lt_iff p _ _).symm⟩⟩

theorem code_lub :
    IsLUB (Set.range fun n => epsilonAbove (Ordinal.type (Sparse.Code.lt (n+1)))) alpha := by
  simp_rw [code_type]
  exact epsilon_lub

end OneY.PairPTO
#print axioms OneY.PairPTO.kappa_minimal
#print axioms OneY.PairPTO.kappa_bounds
#print axioms OneY.PairPTO.fragment_separation
#print axioms OneY.PairPTO.code_lub
