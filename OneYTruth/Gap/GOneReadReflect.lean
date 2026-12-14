import OneYTruth.Gap.GOneReadLift

/-! A padded diagram realizes the pair-reflection clause. The fixed
prefix contains every allowed layer, including the last one. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}


theorem reflect (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R) (rows : Rows H A N R)
    (hi : E < a H) (list : Lists H g.val e) :
    (GOneCalc.reading A N (lcode A e) (acode A R N e)).ImpliesReflect := by
  letI := numOrder H
  have test (i j) : GOneCalc.language (Tests V) N (lcode A e) (acode A R N e) 2 i j ↔ i < j :=
    h.agree i j
  have ord (x y) : GOneCalc.language (Tests V) N (lcode A e) (acode A R N e) 0 x y ↔ L e x y :=
    decode_l A e x y
  have read := decode_a A R N e
  intro n c K θ β f z cn defz inc low ctrl
  subst z
  have cn' := (test _ _).mp cn
  have high (i) (l : i < n) : γ H < labels A e f i :=
    ((ord _ _).mp (low _ ((test _ _).mpr l))).1
  have less (i j) (l : i < j) (p : j < n) : labels A e f i < labels A e f j :=
    ((ord _ _).mp (inc _ _ ((test _ _).mpr l) ((test _ _).mpr p))).2
  have bound (i) (l : i < n) : labels A e f i < (e β).val :=
    ((ord _ _).mp (low _ ((test _ _).mpr l))).2
  let m := shift H (wide A N) n
  let v : Tuple m (Axis H) := fun i => pad A e N f i.val
  let p := price H K (e θ).val
  let d := table R (e β).val p v
  obtain ⟨w,ok,fixed⟩ := lift F h law mix rep rows hi list cn' high less bound
    (K:=K) (θ:=θ) ((read _ _ _ _).mp ctrl).2.2
  change Holds (DiagramCode.language H A 2 1) R d w (labels A e f c) at ok
  change Freeze (labels A e f c) v w at fixed
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨u,code⟩ := drop_code F h D hi list (wide A N) n w ok.code
    (fun i => (ok.low i).trans_le (e _).property)
  let j := fun i (l : i < n) => (⟨shift H (wide A N) i,strict H (wide A N) l⟩ : Ix m)
  have vj (i) (l : i < n) : v (j i l) = labels A e f i := pad_shift h N f _
  have wj (i) (l : i < n) : w (j i l) = labels A e u i := (code i l).symm
  have sm : A.S N < m := (h.step _).trans_le (lower H (wide A N) n)
  let sentinel : Ix m := ⟨_,sm⟩
  have vs : v sentinel = γ H := pad_start h e _ _
  have ws : w sentinel = γ H := (fixed sentinel (vs.trans_lt (high c cn'))).trans vs
  have raised (i) (l : i < n) : γ H < labels A e u i := by
    rw [← ws,← wj i l]
    exact ok.mono (show sentinel < j i l from (h.step _).trans_le (lower H (wide A N) i))
  let anchor := fun k (l : k ≤ N) => (⟨k,((h.lt_succ _ _).mpr l).trans sm⟩ : Ix m)
  have va (k) (l : k ≤ N) : v (anchor k l) = number H k := by
    change pad A e N f k = _
    rw [pad,if_pos ((h.lt_succ _ _).mpr l)]
  have wa (k) (l : k ≤ N) : w (anchor k l) = number H k :=
    (fixed _ ((va k l).trans_lt ((number_lt H k).trans (high c cn')))).trans (va k l)
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i j' ij jn
    have lj := (test _ _).mp jn
    have l := (test _ _).mp ij
    have li := l.trans lj
    refine (ord _ _).mpr ⟨raised i li,?_⟩
    change labels A e u i < labels A e u j'
    rw [← wj i li,← wj j' lj]
    exact ok.mono (show j i li < j j' lj from strict H (wide A N) l)
  · intro i ic
    have l := (test _ _).mp ic
    have li := l.trans cn'
    apply labels_inj (e:=e)
    change labels A e u i = labels A e f i
    rw [← wj i li,← vj i li]
    exact fixed _ ((vj i li).trans_lt (less _ _ l cn'))
  · intro i l
    have li := (test _ _).mp l
    exact (ord _ _).mpr ⟨raised i li, (wj i li).symm.trans_lt (ok.low _)⟩
  · intro k i x y ix xy yn edge
    obtain ⟨hk,_,r⟩ := (read _ _ _ _).mp edge
    have ly := (test _ _).mp yn
    have lx := ((test _ _).mp xy).trans ly
    have li := (le_of_not_gt (mt (test _ _).mpr ix)).trans_lt lx
    refine (read _ _ _ _).mpr ⟨hk,raised i li,?_⟩
    have inner : d.inner 0 (slots (anchor k hk) (j i li)) (j x lx) (j y ly) := by
      simp only [d,table]
      rw [slots_price (va k hk),vj i li,vj x lx,vj y ly]
      exact r
    have ans := ok.inner _ _ _ _ inner
    rw [slots_price (wa k hk),wj i li,wj x lx,wj y ly] at ans
    exact ans
  · intro k i x ix xn earlier edge
    obtain ⟨hk,_,r⟩ := (read _ _ _ _).mp edge
    have lx := (test _ _).mp xn
    have li := (le_of_not_gt (mt (test _ _).mpr ix)).trans_lt lx
    refine (read _ _ _ _).mpr ⟨hk,raised i li,?_⟩
    have ends : d.ends 0 (slots (anchor k hk) (j i li)) (j x lx) := by
      simp only [d,table]
      rw [slots_price (va k hk),vj i li,vj x lx]
      refine ⟨price_lower ?_,r⟩
      rcases earlier with t|⟨a,_,b⟩
      · exact .inl ((test _ _).mp t)
      exact .inr ⟨a,((ord _ _).mp b).2⟩
    have ans := ok.ends _ _ _ ends
    rw [slots_price (wa k hk),wj i li,wj x lx] at ans
    exact ans

#print axioms reflect
end OmegaY.PTO.Gap.Thin.GOneRead
