import OneYTruth.Gap.BoundedSearch
import OneYTruth.Gap.BarePair
import OneYTruth.Gap.GOneCalcBase

/-! Read a numerical band and a root as a pair of ordinary key digits.
The first digit will be fixed during reflection. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}

def key (H : HeadData V) (j : Num V) (q : Axis H) : Key 2 (Axis H) :=
  toLex fun i => if i = 0 then ↑(number H j) else ↑q

def price (H : HeadData V) (j : Num V) (q : Axis H) : Profile 2 1 (Axis H) :=
  InternalHull.Price 0 (key H j q)

structure Rows (H : HeadData V) (A : Raw (Tests V)) (N : Num V)
    (R : InternalHull.Rel 2 1 (Axis H)) : Prop where
  reflect : letI := numOrder H
    ∀ b, b ≤ a H → ∀ p x, R p x b → InternalHull.Request (DiagramCode.language H A 2 1) R p x b
  weaken : letI := numOrder H
    ∀ b, b ≤ a H → ∀ i, i ≤ N → ∀ q q' x, γ H < q' → q' < q →
      R (price H i q) x b → R (price H i q') x b
  seed : letI := numOrder H
    ∃ u b, γ H < u ∧ u < b ∧ b < a H ∧ ∀ i, i ≤ N → R (price H i u) u b

def L (e : Num V ≃ Set.Iic E) (x y : Num V) :=
  γ H < (e x).val ∧ (e x).val < (e y).val

def atom (R : InternalHull.Rel 2 1 (Axis H)) (N : Num V)
    (e : Num V ≃ Set.Iic E) (i q x y : Num V) : Prop :=
  letI := numOrder H
  i ≤ N ∧ γ H < (e q).val ∧ R (price H i (e q).val) (e x).val (e y).val

theorem price_lower {j k : Num V} {q q' : Axis H} (s : letI := numOrder H
    j < k ∨ j = k ∧ q < q') : price H j q < price H k q' := by
  letI := numOrder H
  refine Prod.Lex.lt_iff.mpr (.inr ⟨rfl,?_⟩)
  rcases s with l|⟨rfl,l⟩
  · refine ⟨0,fun i h => (Fin.not_lt_zero i h).elim,?_⟩
    exact WithTop.coe_lt_coe.mpr l
  refine ⟨1,?_,?_⟩
  · intro i h
    have : i = 0 := by omega
    subst i
    rfl
  exact WithTop.coe_lt_coe.mpr l

theorem trans (e : Num V ≃ Set.Iic E) (x y z : Num V) (l : L e x y) (t : L e y z) :
    L e x z := ⟨l.1,l.2.trans t.2⟩

theorem weaken (rows : Rows H A N R) (hi : E < a H)
    (i p q x y : Num V) (l : L e p q) (t : atom R N e i q x y) :
    atom R N e i p x y :=
  ⟨t.1,l.1,rows.weaken _ ((e y).property.trans hi.le) _ t.1 _ _ _ l.1 l.2 t.2.2⟩

end OmegaY.PTO.Gap.Thin.GOneRead
