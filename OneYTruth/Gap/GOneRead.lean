import OneYTruth.Gap.GOneReadReflect

/-! Interpreting a represented pair table of arbitrary internal height
as an order and an edge set in the arithmetic reduct. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}


theorem witness (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V))
    (rep : RowMatrix.Represents H A T R) (rows : Rows H A N R) :
    GOneCalc.Witness A (Reals V) N := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨u,b,gu,ub,hb,seed⟩ := rows.seed
  obtain ⟨g,e,list⟩ := Enumeration.head_bijection H hc (gu.trans ub) hb
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  obtain ⟨l,d⟩ := codes P hb list rep N
  refine ⟨_,l,_,d,⟨?_,?_,?_,reflect F h law mix rep rows hb list⟩,induction A hb list⟩
  · intro x y z xy yz
    exact (decode_l A e x z).mpr (trans e x y z
      ((decode_l A e _ _).mp xy) ((decode_l A e _ _).mp yz))
  · obtain ⟨x,hx⟩ := e.surjective ⟨u,ub.le⟩
    obtain ⟨y,hy⟩ := e.surjective ⟨b,show b ≤ b from le_rfl⟩
    refine ⟨x,y,(decode_l A e _ _).mpr ?_,?_⟩
    · unfold L
      rw [hx,hy]
      exact ⟨gu,ub⟩
    intro k l
    have low : k ≤ N := le_of_not_gt (mt (h.agree N k).mpr l)
    apply (decode_a A R N e _ _ _ _).mpr
    unfold atom
    rw [hx,hy]
    exact ⟨low,gu,seed k low⟩
  · intro k p q x y lt ax
    exact (decode_a A R N e _ _ _ _).mpr (weaken rows hb k p q x y
      ((decode_l A e _ _).mp lt) ((decode_a A R N e _ _ _ _).mp ax))

#print axioms witness
end OmegaY.PTO.Gap.Thin.GOneRead
