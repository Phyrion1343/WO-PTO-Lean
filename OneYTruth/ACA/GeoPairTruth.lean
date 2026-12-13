import OneYTruth.ACA.GeoPairNames
import OneYTruth.ACA.GeoPairReflect
import OneYTruth.ACA.GeoPairSemantics

/-! The canonical order and positive atom programs provide simultaneous
witnesses to all finite clauses in every transferred number structure.
No assertion about transfer of well-foundedness is used here. -/
namespace OneY.PairPTO.ACA
namespace PairClause
open Transfer Sparse.Least

private noncomputable def base (n : Nat) :=
  standard ∘ symbols (n+1) (indexOf (Calibration.pair n).index) (atomIndex (n+1))

private theorem order (n : Nat) : base n 0 = Sparse.Code.lt (n+1) := by
  change standard (indexOf (Calibration.pair n).index) = _
  rw [standard_index,program_eq]
  rfl

private theorem less (n : Nat) : base n 2 = (fun x y => x < y) := standard_less

private theorem layer (n : Nat) : base n 6 = (fun x _ => x < n + 1) := standard_layer (n+1)

private noncomputable def data (n : Nat) : Reading (base n) where
  G := PairGraph.nat standard_left standard_right
  lookup := fetch
  get := standard_fetch

private theorem value (n : Nat) : (data n).val = entry := by
  funext x y
  exact fetch_pair x y

private theorem edgeValue (n : Nat) : (data n).R = Sparse.Code.rel (n+1) := by
  funext k p x y
  change standard (atomIndex (n+1)) (Nat.pair k p) (Nat.pair x y) = _
  simp [standard_atom,atom]

private theorem laws (n : Nat) : (data n).Laws := by
  have pos := Nat.zero_lt_succ n
  let W := Sparse.Code.pair pos
  constructor
  · rw [order]
    exact Sparse.Code.irrefl pos
  · rw [order]
    exact fun _ _ _ => Sparse.Code.trans pos
  · rw [order]
    exact Sparse.Code.total pos
  · rw [order,layer,edgeValue]
    exact ⟨W.left,W.right,W.ordered,W.initial⟩
  · rw [order,layer,edgeValue]
    exact fun _ _ _ _ => W.shape
  · rw [order,edgeValue]
    exact fun _ _ _ _ _ => W.weaken
  · have all : ReflectAll (Sparse.Code.lt (n+1)) (Sparse.Code.rel (n+1)) := reflect_all W
    simpa only [Reading.ImpliesReflect,Reading.Inc,Reading.Low,Reading.Keep,Reading.End,
      less,order,value,edgeValue,Nat.not_lt,ReflectAll,Sorted,Bound,Keep,Endpoint] using all

theorem standard_body (n : Nat) (ρ : Nat → Nat) :
    body.Real (standard ∘ symbols (n+1) (indexOf (Calibration.pair n).index)
      (atomIndex (n+1))) (fun _ => False) ρ :=
  ((data n).real_body ρ).mpr (laws n)

end PairClause

open PairClause

theorem Transfer.pair_witness {N : Type} {W : Nat → N → N → Prop} {P : N → Prop}
    (h : Transfer standard W P) (n : Nat) (ρ : Nat → N) :
    body.Real (W ∘ symbols (n+1) (indexOf (Calibration.pair n).index)
      (atomIndex (n+1))) P ρ := by
  let j := symbols (n+1) (indexOf (Calibration.pair n).index) (atomIndex (n+1))
  exact (number_real W P j body ρ).mp (h.truth (number j body)
    ((number_pure j body).mpr PairClause.pure)
    (fun σ => (number_real standard _ j body σ).mpr (standard_body n σ)) ρ)

end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.Transfer.graph_set
#print axioms OneY.PairPTO.ACA.Transfer.pair_witness
