import OneY.PairPTO.Port
import OneY.PairPTO.FuelStep
import OneY.PairPTO.NativeTransition

/-!
# Simulating complete geometric rounds by actual 1-Y descent

The port is fixed before the next script is known. The induction on a
finite preparation script works backwards on the number of reserve
columns required. Opening the port then gives a strict first step,
even if the script contains no preparations at all.
-/

namespace OneY.PairPTO.Native

open Numeric

variable {s B n m l c u k j : Nat} {D E : Scores} {f e : Nat → Nat} {t : ZeroY.Expr}

/-- Pay at the physical row B + 2j. All columns between the chosen
endpoint and the current last column are left out of the new model. -/
theorem Fuel.pay (a : Fuel s B n D f t (l+1)) (hs : 0 < s) (hB : 2 ≤ B)
    (hcu : c < u) (hu : u < n) (hk : k < s) (hpay : j+1 ≤ D k c u) :
    ∃ g v, ExpansionPath t v ∧
      Fuel s B (n + (u-c)) (Scores.copy D c u k j) g v l := by
  let x := t.values.length - 1
  have inside : ∀ {i}, i < n → f i < x := by
    intro i hi
    exact Nat.lt_trans (Nat.lt_succ_self _) (a.inside hi)
  have len : t.values.length = x + 1 := by
    have := a.inside hu
    unfold x
    omega
  have alive : (word t).row.forest.Ancestor (f u) x :=
    (ParentForest.Ancestor.direct (F := (word t).row.forest) (a.follower hu)).trans
      (a.active hu)
  obtain ⟨t', path, len', _, _, p, root⟩ := endpoint t len (Or.inl alive)
    (a.scale.increasing hcu hu) (a.scale.pay hk hcu hu hpay)
  have tr := transition (s := s) a.scale.increasing inside hcu hu len' p root
  have scaled := a.scale.simulate hcu hu tr
  obtain ⟨v, more, endFuel⟩ := a.step hs hB hcu hu hk hpay rfl len' p root scaled
  exact ⟨_, v, (path.tail 1).trans more, endFuel⟩

/-- For any finite script and desired remaining reserve we can choose
a sufficient initial reserve, independently of the physical word. -/
theorem run_prepare (hs : 0 < s) (hB : 2 ≤ B) (p : Scores.Prepare s n D m E e) (l : Nat) :
    ∃ L, ∀ {f t}, Fuel s B n D f t L →
      ∃ g v, ExpansionPath t v ∧ Fuel s B m E g v l := by
  induction p generalizing l with
  | refl => exact ⟨l, fun h => ⟨_, _, .refl _, h⟩⟩
  | step _ hcu hu hk hpay ih =>
    obtain ⟨L, run⟩ := ih (l+1)
    refine ⟨L, ?_⟩
    intro f t h
    obtain ⟨g, v, path, a⟩ := run h
    obtain ⟨g', v', more, a'⟩ := a.pay hs hB hcu hu hk hpay
    exact ⟨g', v', path.trans more, a'⟩

theorem port_run (hs : 0 < s) (hB : 2 ≤ B) (h : Port s B n D f t)
    (round : Scores.Round s n D m E) :
    ∃ g v, StrictDescent v t ∧ Port s B m E g v := by
  obtain ⟨w, F, e, p, lt, rfl⟩ := round
  obtain ⟨L, run⟩ := run_prepare hs hB p 0
  obtain ⟨a, first, supply⟩ := h.fuel L
  obtain ⟨g, b, path, last⟩ := run supply
  obtain ⟨v, tail, next⟩ := last.toLive.trim lt
  refine ⟨g, v, ?_, next⟩
  rcases (path.trans tail).eq_or_strictDescent with rfl | descent
  · exact first
  · exact Relation.TransGen.trans descent first

end OneY.PairPTO.Native
