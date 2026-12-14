import OneYTruth.Gap.GOneCalcSlice

/-! The first-order parameters of a slice of the sparse plan. The fresh
indices belong to the interpreted signature, not the WO program. -/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

noncomputable section
theorem base_exists : ∃ i : ℕ, leftIndex < i ∧ rightIndex < i ∧ lessIndex < i :=
  ⟨leftIndex + rightIndex + lessIndex + 1, by omega, by omega, by omega⟩

def slot0 := base_exists.choose
def slot1 := slot0 + 1
def slot2 := slot0 + 2
def slot3 := slot0 + 3
def slot4 := slot0 + 4
def slot5 := slot0 + 5
def slot6 := slot0 + 6

def spec (a b e L i : ℕ) : Mode :=
  if i < slot0 then .direct i
  else match i - slot0 with
    | 0 => .indexed a
    | 1 => .indexed b
    | 2 => .direct succIndex
    | 3 => .direct lookupIndex
    | 4 => .indexed e
    | 5 => .indexed L
    | _ => .layers

def slots : ℕ → ℕ
  | 0 => slot0
  | 1 => slot1
  | 2 => slot2
  | _ => slot3

variable (a b e L : ℕ) (R : Raw W) (r : N)

set_option maxHeartbeats 150000

theorem at_left : slice (spec a b e L) R r leftIndex = W leftIndex := by
  have l : leftIndex < slot0 := base_exists.choose_spec.1
  simp [slice,spec,l,Mode.interp]
theorem at_right : slice (spec a b e L) R r rightIndex = W rightIndex := by
  have l : rightIndex < slot0 := base_exists.choose_spec.2.1
  simp [slice,spec,l,Mode.interp]
theorem at_less : slice (spec a b e L) R r lessIndex = W lessIndex := by
  have l : lessIndex < slot0 := base_exists.choose_spec.2.2
  simp [slice,spec,l,Mode.interp]
theorem at_edge : slice (spec a b e L) R r slot4 = fun x y => W e (R.pair r x) y := by
  simp [slice,spec,slot4,Mode.interp]
theorem at_order : slice (spec a b e L) R r slot5 = fun x y => W L (R.pair r x) y := by
  simp [slice,spec,slot5,Mode.interp]
theorem at_layer : slice (spec a b e L) R r slot6 = fun x _ => ¬ W lessIndex r x := by
  simp [slice,spec,slot6,Mode.interp]

private def ops (wa po : N → N) : ℕ → N → N
  | 0 => fun x => wa (R.pair r x)
  | 1 => fun x => po (R.pair r x)
  | 2 => R.S
  | _ => R.lookup

variable {a b}

def chart {wa po : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y)
    (l : W leftIndex = fun x y => R.left x = y) (t : W rightIndex = fun x y => R.right x = y) :
    Chart (slice (spec a b e L) R r) slots where
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,
    (at_left _ _ _ _ _ _).trans l,(at_right _ _ _ _ _ _).trans t⟩
  op := ops R r wa po
  graph i := by
    have su : W succIndex = fun x y => R.S x = y :=
      funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
    have lo : W lookupIndex = fun x y => R.lookup x = y :=
      funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
    match i with
    | 0 => simp [slice,spec,slots,Mode.interp,w,ops]
    | 1 => simp [slice,spec,slots,slot1,Mode.interp,p,ops]
    | 2 => simp [slice,spec,slots,slot2,Mode.interp,su,ops]
    | _ + 3 => simp [slice,spec,slots,slot3,Mode.interp,lo,ops]

theorem chart_plan {wa po : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y)
    (l : W leftIndex = fun x y => R.left x = y) (t : W rightIndex = fun x y => R.right x = y) :
    (chart e L R r w p l t).plan slot4 =
      (⟨fun i => wa (R.pair r i),fun i j => po (R.pair r (R.pair i j)),
         fun i k m x y => slice (spec a b e L) R r slot4 i
           (R.pair k (R.pair m (R.pair x y)))⟩ : Plan N) := by
  simp only [Chart.plan,chart,ops]

theorem nat_plan (r : ℕ) (w : standard a = fun x y => width x = y)
    (p : standard b = fun x y => position x = y) (f : standard e = stageEdge) :
    (chart e L standardModel r w p standard_left standard_right).plan slot4 = stages (r+1) := by
  have wid : (fun i => width (Nat.pair r i)) = (stages (r+1)).width := by
    funext i
    simp [width]
  have po : (fun i j => position (Nat.pair r (Nat.pair i j))) = (stages (r+1)).pos := by
    funext i j
    simp [position]
  have ed : (fun i k l x y => slice (spec a b e L) standardModel r slot4 i
       (Nat.pair k (Nat.pair l (Nat.pair x y)))) = (stages (r+1)).edge := by
    funext i k l x y
    rw [at_edge,f]
    change stageEdge (Nat.pair r i) _ = _
    simp [stageEdge]
  refine (chart_plan e L standardModel r w p standard_left standard_right).trans ?_
  rw [show standardModel.pair = Nat.pair from rfl,wid,po,ed]

theorem nat_valid (w : standard a = fun x y => width x = y)
    (p : standard b = fun x y => position x = y) (f : standard e = stageEdge)
    (code : ∀ r x y, standard L (Nat.pair r x) y ↔ (Calibration.pair r).lt x y) :
    ∀ r ρ, (PlanLanguage.body slots slot4 slot5 slot6).Real
      (slice (spec a b e L) standardModel r) (fun _ => False) ρ := by
  intro r ρ
  let I := chart e L standardModel r w p standard_left standard_right
  rw [PlanLanguage.real_body I slot4 ((at_less a b e L standardModel r).trans standard_less) slot5 slot6 Nat.zero_le ρ]
  have order : slice (spec a b e L) standardModel r slot5 = Sparse.Code.lt (r+1) := by
    rw [at_order]
    exact funext fun x => funext fun y => propext (code _ _ _)
  have layer : (fun x => slice (spec a b e L) standardModel r slot6 x x) = fun x => x < r+1 := by
    rw [at_layer,standard_less]
    exact funext fun x => propext (by omega)
  rw [show I.plan slot4 = stages (r+1) from nat_plan e L r w p f,order,layer]
  exact canonical (Nat.succ_pos _)
end
#print axioms nat_valid
end OmegaY.PTO.Gap.GOneCalc
