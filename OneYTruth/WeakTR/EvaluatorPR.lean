import OneYTruth.WeakTR.Evaluator

/-! The resulting program has no unbounded search. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

open Plate
variable {v : α → List ℕ} {z : α → Address} {k : α → ℕ}
theorem plate_pr (a : Primrec v) (b : Primrec z) (d : Primrec k) :
    Primrec fun x => plate (v x) (z x) (k x) :=
  (Primrec.nat_sub.comp (Primrec.list_length.comp a) (Primrec.const 1)).pair
    (d.pair (b.pair (layer_pr.comp a d)))

theorem width_pr (a : Primrec v) (b : Primrec z) (d : Primrec k) :
    Primrec fun x => width (v x) (z x) (k x) := by
  have n := Primrec.nat_sub.comp (Primrec.list_length.comp a) (Primrec.const 1)
  exact Primrec.nat_add.comp n (Primrec.nat_mul.comp d
    (Primrec.nat_sub.comp n (Primrec.snd.comp (Primrec.snd.comp b))))

theorem upper_pr (a : Primrec v) (b : Primrec z) (d : Primrec k) :
    Primrec fun x => upper (v x) (z x) (k x) := by
  have p := plate_pr a b (Primrec.fst.comp b)
  exact bottom_pr.comp p (primrec_tab (width_pr a b d)
    (Primrec₂.mk (apex_pr.comp (p.comp Primrec.fst) Primrec.snd)))

theorem descend_pr {w : α → List ℕ} (a : Primrec v) (b : Primrec z) (d : Primrec k)
    (e : Primrec w) : Primrec fun x => descend (v x) (z x) (k x) (w x) :=
  Primrec.list_foldr (h:=fun x u => bottom (plate (v x) (z x) u.1) u.2)
    (Primrec.list_range.comp d) e
    (Primrec₂.mk (bottom_pr.comp (plate_pr (a.comp Primrec.fst) (b.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))

theorem compute_pr : Primrec₂ compute := by
  apply Primrec₂.mk
  have a := @Primrec.fst (List ℕ) ℕ _ _
  have n := Primrec.nat_sub.comp (Primrec.list_length.comp a) (Primrec.const 1)
  unfold compute
  apply Primrec.ite (Primrec.eq.comp a (Primrec.const [])) (Primrec.const [])
  apply Primrec.option_casesOn (search_pr.comp a n) (Primrec.list_take.comp n a)
  apply Primrec₂.mk
  have u := @Primrec.fst (List ℕ × ℕ) Address _ _
  exact descend_pr (a.comp u) Primrec.snd (Primrec.fst.comp Primrec.snd)
    (upper_pr (a.comp u) Primrec.snd (Primrec.snd.comp u))

theorem primitive_expansion :
    ∃ f : List ℕ → ℕ → List ℕ, Primrec₂ f ∧
      ∀ t : ZeroY.Expr, ∀ n, f t.values n = (expand t n).values :=
  ⟨compute,compute_pr,compute_eq⟩

#print axioms primitive_expansion

end OneY.WeakTR.Chart
