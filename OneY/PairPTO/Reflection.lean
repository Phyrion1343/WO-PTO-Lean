import OneY.Dynamics

/-!
The semantic part of the finite reflection pair principle F_r.
Levels outside [0,r) have no atoms. The initial graph is computed from
the actual seed. No representation axiom for arbitrary words is needed.
-/
namespace OneY.PairPTO
open OneY.Numeric OneY.RootIndexed

/-- Arithmetic data of a witness. The carrier is the field of its order.
Well-foundedness and countability are kept separate from the finite laws. -/
structure Pair (r : Nat) {X : Type} (lt : X → X → Prop) where
  rel : Nat → X → X → X → Prop
  left : X
  right : X
  ordered : lt left right
  shape : ∀ {k i x y}, rel k i x y → k < r ∧ (i = x ∨ lt i x) ∧ lt x y
  weaken : ∀ {k i j x y}, lt i j → rel k j x y → rel k i x y
  initial : ∀ k, k < r → rel k left left right
  reflect : FiniteReflection lt (fun _ => True) rel

variable {X : Type} {lt : X → X → Prop} {r : Nat}

namespace Pair
variable (W : Pair r lt)

def Label (s : ZeroY.Expr) (b : X) : Prop :=
  LastRepresentation lt (fun _ => True) W.rel (exprDiagram s) b

/-- Every edge on the two-column seed has root and parent 0, child 1,
and layer < r. The last bound follows from the actual extraction budget. -/
theorem seed_label : W.Label (.seed r) W.right := by
  let f : Nat → X := fun i => if i = 0 then W.left else W.right
  refine ⟨show 0 < 2 by decide, f, ⟨fun _ _ => trivial, ?_, ?_⟩, rfl⟩
  · intro i j hij hj
    change j < 2 at hj
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    rw [hi, hj']
    exact W.ordered
  · let a := rootedSequence (ZeroY.Expr.seed r).values (ZeroY.Expr.seed r).legal
    apply (diagram_relations_iff W.rel f _ 2 (originalMountain a)).mpr
    intro k _ c hc row p hp
    have hpc := ((originalMountain a k).row row).parent_left hp
    have hr := (originalMountain a k).rootAt_of_parent hp
    have hr' := (originalMountain a k).rootAt_le row p
    have hc1 : c = 1 := by omega
    have hp0 : p = 0 := by omega
    have hroot : (originalMountain a k).rootAt row c = 0 := by omega
    have hv := (rows (layers a k).row row).parent_values hp
    have hu := rows_value_antitone (layers a k).row (Nat.zero_le row) c
    change (rows (layers a k).row row).value c ≤ (layers a k).row.value c at hu
    have hb := layers_value_budget a k c (by omega)
    have hb0 : a.row.value c = r+1 := by rw [hc1]; rfl
    rw [hroot, hc1, hp0]
    exact W.initial k (by omega)

/-- A strict finite path ending in a nonempty word lowers the last label. -/
theorem descend (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {s t : ZeroY.Expr} {b : X} (path : StrictDescent t s)
    (hs : W.Label s b) (ht : t.values ≠ []) :
    ∃ a, lt a b ∧ W.Label t a := by
  have one : ∀ {x y : ZeroY.Expr} {d : X}, Step y x → W.Label x d →
      y.values ≠ [] → ∃ e, lt e d ∧ W.Label y e := by
    intro x y d h hx hy
    obtain ⟨_, N, rfl⟩ := step_iff_nonempty.mp h
    exact expand_lastRepresentation_lower lt _ W.rel tr (fun h => (W.shape h).2.2)
      W.weaken W.reflect x N d hx (List.length_pos_iff.mpr hy)
  induction path generalizing b with
  | single h => exact one h hs ht
  | @tail mid _ prior last ih =>
    have hmid : mid.values ≠ [] := by
      intro he
      have hem : mid = ZeroY.Expr.empty := ZeroY.Expr.ext he
      subst mid
      have hpath := path_of_strictDescent prior
      have hz : ∀ z, ExpansionPath ZeroY.Expr.empty z → z = ZeroY.Expr.empty := by
        intro z h
        induction h with
        | refl => rfl
        | tail _ N h => rw [h, expand_empty]
      exact ht (by rw [hz _ hpath]; rfl)
    obtain ⟨m, hm, hrep⟩ := one last hs hmid
    obtain ⟨a, ha, ha'⟩ := ih hrep
    exact ⟨a, tr ha hm, ha'⟩

end Pair
end OneY.PairPTO
