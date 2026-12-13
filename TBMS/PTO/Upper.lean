import TBMS.PTO.Transport
import TBMS.WellOrdering

namespace TBMS.PTO.Static
open YesMetaZFC.BMS Ordinal Native Bands Geometry
noncomputable section
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {L : Nat → Nat → Prop}
    (W : Static L ((· < ·) : X → X → Prop)) {Θ : Ordinal}
    (e : Set.Iic Θ → Nat) (he : ∀ ⦃a b⦄, a < b → L (e a) (e b))
    {A B : BandMatrix Θ}

def weight (f : W.labels e A) : Ordinal.{0} :=
  (Θ+2) * typein ((· < ·) : X → X → Prop) (f.label A.last) + Order.succ A.lastHeight.val

theorem end_lt (f : W.labels e A) {z : Ordinal.{0}}
    (l : typein ((· < ·) : X → X → Prop) (f.label A.last) < z) :
    W.weight e f < (Θ+2)*z := by
  apply lt_of_lt_of_le _ (mul_le_mul_right (Order.succ_le_of_lt l) (Θ+2))
  rw [Ordinal.mul_succ,weight]
  apply add_lt_add_right
  have h : Order.succ A.lastHeight.val ≤ Order.succ Θ := Order.succ_le_succ A.lastHeight.property
  exact h.trans_lt (by rw [Order.succ_eq_add_one]; exact add_lt_add_right one_lt_two _)

include he in
theorem decrease (h : BandTransition B A) (f : W.labels e A) :
    ∃ g : W.labels e B, W.weight e g < W.weight e f := by
  obtain ⟨g,l|⟨eq,lt⟩⟩ := W.falls e he h f
  · exact ⟨g,(W.end_lt e g ((typein_lt_typein _).mpr l)).trans_le le_self_add⟩
  · refine ⟨g,?_⟩
    rw [weight,weight,eq]
    exact add_lt_add_right (Order.succ_lt_succ (show B.lastHeight.val < A.lastHeight.val from lt)) _

variable {M : HeightModel} (adm : Admissible M)

include he adm in
theorem rank_bound {x : Expr} (hx : Acc FiniteStep x) (dom : PhysicalDomain M x)
    (live : x ≠ .nil) (bd : heightBound M x ≤ Θ) (f : W.labels e (encode M x live Θ bd)) :
    hx.rank ≤ W.weight e f := by
  induction hx with
  | intro x down ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,h⟩
    apply Order.succ_le_iff.mpr
    obtain ⟨_,i,fs⟩ := finiteStep_iff_fs.mp h
    obtain ⟨d,l,t⟩ := physical_step adm dom live fs
    by_cases hy : y = .nil
    · subst y
      rw [rank_nil]
      unfold weight
      exact lt_of_le_of_lt zero_le (lt_add_of_pos_right _ (Order.lt_succ_of_le zero_le))
    obtain ⟨g,sm⟩ := W.decrease e he (t Θ bd hy) f
    exact (ih _ h d hy (l.trans bd) g).trans_lt sm

theorem start (A : BandMatrix Θ) (h : A.matrix.raw.length = 2) :
    Nonempty (W.labels e A) := by
  let v (j : Fin A.matrix.raw.length) := if j.val = 0 then W.p else W.E
  refine ⟨⟨v,?_,?_⟩⟩
  · intro i j l
    change v i < v j
    simp only [v,if_pos (show i.val = 0 by omega),if_neg (show j.val ≠ 0 by omega)]
    exact W.lt
  · intro k i j a
    have ij := isAncestor_lt a
    refine ⟨A.supported a,?_⟩
    simp only [v,if_pos (show i.val = 0 by omega),if_neg (show j.val ≠ 0 by omega)]
    exact W.initial _

include W he adm in
theorem lift_bound {h : Expr} (ha : M.admits h) (reg : h.Regular)
    (bd : M.height h ≤ Θ) (acc : Acc FiniteStep (liftHeight h)) :
    acc.rank < (Θ+2) * type ((· < ·) : X → X → Prop) := by
  have dom := (liftHeight_mem M adm ha reg).physical
  have live : liftHeight h ≠ .nil := by simp [liftHeight]
  have b : heightBound M (liftHeight h) ≤ Θ := by
    rw [heightBound,singleHeight_grid M (adm.positive _ ha).ne']
    simpa using bd
  obtain ⟨f⟩ := start W e (encode M _ live Θ b) (by simp [encode,liftHeight,Native.one,Expr.columns])
  exact (W.rank_bound e he adm acc dom live b f).trans_lt (W.end_lt e f (typein_lt_type _ _))

end
end TBMS.PTO.Static
#print axioms TBMS.PTO.Static.lift_bound
