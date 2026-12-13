import OneY.PairPTO.Layout
import OneY.PairPTO.Realized

namespace OneY.PairPTO
open Components Scores Migration Source
namespace Layout

variable {r n z c u k θ : Nat} {M T : Prices} {D : Scores}
  {C : Nat → Nat} {A : Activity}

theorem roles_old {x : Nat} (inc : ∀ {a b}, a < b → b < n → C a < C b)
    (hcu : c < u) (hu : u < n) (_hx : x < n) :
    roles C c u (Price.old c u x) = Price.old (C c) (C u) (C x) := by
  by_cases lt : x < c
  · rw [Price.old_of_lt lt, roles_input (Nat.lt_trans lt hcu),
      Price.old_of_lt (inc lt (Nat.lt_trans hcu hu))]
  · have hc : c ≤ x := by omega
    have h : u ≤ Price.old c u x := by rw [Price.old_of_ge hc]; omega
    rw [roles_suffix h, origin_old hcu]

/-- Online issuance, if needed, is over before this step. The actual row
is the head of the maximum price and can exceed the logical control. -/
theorem main (H : Layout r n z M D C T A)
    (src : M.Valid r n) (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n)
    (hk : k < r) (pay : θ+1 ≤ M k c u) (ready : ∀ p, θ = p+1 → A k p c) :
    let j := payRow M D T c u k
    let F := Prices.copy M c u k θ
    let E := Scores.copy D (C c) (C u) (k+1) j
    Prepare (r+2) z D (z+(C u-C c)) E (Price.old (C c) (C u)) ∧
      Layout r (n+(u-c)) (z+(C u-C c)) F E (roles C c u)
        (fun i => heads C (T i) c u) (live (n+(u-c)) F) := by
  have paid := replay_all src v (by omega) H.layer hcu hu hk pay ready
  have U := H.semantic hu
  have prep := Prepare.one (H.inc hcu hu) U.bound (show k+1 < r+2 by omega) paid.1
  refine ⟨prep,fun a b => roles_inc hcu hu H.inc a b,?_,paid.2,?_⟩
  · intro p hp
    exact (H.semantic (origin_bound hu hp)).copy v (by omega) H.inc hcu hu
      (by omega) (by omega) paid.1 U (view_roles hcu hu H.inc hp)
  · intro i p x hi tx
    have L := replay_layer src v (by omega) H.layer hcu hu hk pay ready hi
    have old := L.src.ticket L.rep.registry L.ready tx
    exact (H.service hi old).copy v (by omega) H.inc hcu hu
      (by omega) (by omega) paid.1 U (L.src.view L.rep.toPlacement L.ready tx)

/-- Combined finite simulation with compatibility on every old name. -/
theorem fire (H : Layout r n z M D C T (live n M))
    (src : M.Valid r n) (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n)
    (hk : k < r) (pay : θ+1 ≤ M k c u) :
    let F := Prices.copy M c u k θ
    ∃ w E e C' T', Prepare (r+2) z D w E e ∧
      Layout r (n+(u-c)) w F E C' T' (live (n+(u-c)) F) ∧
      ∀ x, x < n → C' (Price.old c u x) = e (C x) := by
  obtain ⟨w,E,e,V,B,p,J,ready⟩ := H.prepare src v hcu hu hk pay
  obtain ⟨q,K⟩ := J.main src (p.valid v) hcu hu hk pay ready
  exact ⟨_,_,_,_,_,p.trans q,K,fun _ hx => roles_old J.inc hcu hu hx⟩

def realized (S : Stage r) (z : Nat) (D : Scores) (labels : Nat → Nat) : Prop :=
  ∃ C T, Layout r S.width z S.M D C T (live S.width S.M) ∧ labels = C ∘ S.pos

/-- Fixed width six (two semantic roles, each with its two private points).
The terminal reserve is outside this width. -/
def simulation (r : Nat) : Replay r (r+2) 6 where
  holds := realized
  start := ⟨_,_,_,initial r 2,rfl⟩
  bound := by
    rintro S z D _ x ⟨C,T,H,rfl⟩ hx
    exact (H.semantic (S.slot hx)).bound
  ordered := by
    rintro S z D _ x y ⟨C,T,H,rfl⟩ h
    exact H.inc h.2.2 (S.slot h.2.1)
  rail := by
    rintro S z D _ x y ⟨C,T,H,rfl⟩ h
    have h' := (H.semantic (S.slot h.2.1)).rail (S.slot h.1)
      (Nat.le_of_lt (H.inc h.2.2 (S.slot h.2.1)))
    exact ⟨h'.le,Nat.lt_succ_of_lt h'.valid,h'.score⟩
  frame := by
    rintro S z D _ E ⟨C,T,H,rfl⟩ v eq
    exact ⟨C,T,H.frame S.valid (v.trim (Nat.le_succ _)) eq,rfl⟩
  pay := by
    rintro S z D _ ⟨C,T,H,rfl⟩ v a ok
    obtain ⟨w,E,e,F,U,p,J,old⟩ := H.fire S.valid (v.trim (Nat.le_succ _))
      ok.2.2.1.2.2 (S.slot ok.2.2.1.2.1) ok.1 ok.2.2.2
    refine ⟨w,E,e,F ∘ (S.fire a ok).pos,p.appendLast,⟨F,U,J,rfl⟩,?_⟩
    intro x hx
    simp only [Function.comp_apply,S.pos_old a ok hx,old _ (S.slot hx)]

end Layout

/-- Every predecessor in the infinite fair source order can be realized
in one nonempty truncation round, uniformly from the given representation. -/
theorem source_to_round {r t z : Nat} {x y : Point r} {D : Scores}
    (h : (Layout.simulation r).Mark x t z D) (lt : Source.lt y x) :
    ∃ u w F, Scores.Round (r+2) (z+1) D (w+1) F ∧
      (Layout.simulation r).Mark y u w F :=
  (Layout.simulation r).descend (by omega) h lt

end OneY.PairPTO

#print axioms OneY.PairPTO.source_to_round
#print axioms OneY.PairPTO.Source.pair
