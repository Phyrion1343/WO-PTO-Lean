import OneYTruth.Gap.GOneReadPad

/-! Apply the represented table to an entire padded list, including
all true interior facts and all strictly cheaper endpoint facts. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}


theorem lift (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R) (rows : Rows H A N R)
    (hi : E < a H) (list : Lists H g.val e) {n c f K θ β : Num V}
    (cn : letI := numOrder H; c < n)
    (up : letI := numOrder H; ∀ i, i < n → γ H < labels A e f i)
    (inc : letI := numOrder H; ∀ i j, i < j → j < n → labels A e f i < labels A e f j)
    (lo : letI := numOrder H; ∀ i, i < n → labels A e f i < (e β).val)
    (edge : R (price H K (e θ).val) (labels A e f c) (e β).val) :
    letI := numOrder H
    let m := shift H (wide A N) n
    let v : Tuple m (Axis H) := fun i => pad A e N f i.val
    let d := table R (e β).val (price H K (e θ).val) v
    ∃ w, Holds (DiagramCode.language H A 2 1) R d w (labels A e f c) ∧
      Freeze (labels A e f c) v w := by
  letI := numOrder H
  let m := shift H (wide A N) n
  let v : Tuple m (Axis H) := fun i => pad A e N f i.val
  let p := price H K (e θ).val
  let d := table R (e β).val p v
  have b := (e β).property.trans_lt hi
  have gb := (up c cn).trans (lo c cn)
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨y,hy⟩ := to_code F h D hi list (pad_point D hi list N f)
    (pad_bound (gb.trans_le (e β).property) N f) m
  have same : (fun i : Ix m => labels A e y i.val) = v := funext fun i => hy i.val i.property
  have r : TupleCode.Coded H m v := same ▸ TupleCode.tuple D hi list m y
  have mono : StrictMono v := fun i j l => pad_mono h up inc N _ _ l j.property
  have lowerV : Low v (e β).val := by
    intro i
    change pad A e N f i.val < _
    by_cases s : i.val < wide A N
    · rcases ((h.lt_succ (A.S N) _).mp s).lt_or_eq with ll|eq
      · rw [pad,if_pos ll]
        exact (number_lt H _).trans gb
      rw [eq,pad_start h]
      exact gb
    have eq := down_equation (le_of_not_gt s : wide A N ≤ i.val)
    have t := (strict H (wide A N)).lt_iff_lt.mp (eq.trans_lt i.property)
    exact ((congrArg (pad A e N f) eq.symm).trans (pad_shift h N f _)).trans_lt (lo _ t)
  have input : Holds (DiagramCode.language H A 2 1) R d v (e β).val :=
    ⟨r,mono,lowerV,fun _ _ _ _ w => w,fun _ _ _ w => w.2⟩
  exact rows.reflect _ b.le _ _ edge m d (DiagramCode.close F h law mix rep m v r _ b p)
    v input (fun _ _ _ w => w.1)

theorem drop_code (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (D : PairGraph.Defines H (Digit A)) (hi : E < a H) (list : Lists H g.val e)
    (w n : Num V) :
    letI := numOrder H
    ∀ v : Tuple (shift H w n) (Axis H), TupleCode.Coded H (shift H w n) v → Low v E →
      ∃ z, ∀ i (l : i < n), labels A e z i = v ⟨shift H w i,strict H w l⟩ := by
  letI := numOrder H
  intro v r low
  obtain ⟨x,y⟩ := TupleCode.encode D F h hi list _ v r low
  let f := fun i => labels A e x (shift H w i)
  have p : Point H {nat} f :=
    label_point D hi list (Eval.constant H x)
      (Eval.op (arith H).addDef (Eval.constant H w) (Eval.number (a := id) H (.inl rfl)))
  obtain ⟨z,fill⟩ := to_code F h D hi list p (fun i => (e _).property) n
  exact ⟨z,fun i l => (fill i l).trans (y ⟨shift H w i,strict H w l⟩)⟩

def slots {W : Type} [LinearOrder W] {n : W} (i j : Ix n) : Form 2 n :=
  fun t => if t = 0 then some i else some j

theorem slots_price {n j : Num V} :
    letI := numOrder H
    ∀ {v : Tuple n (Axis H)} {i : Ix n}, v i = number H j →
      ∀ u, InternalHull.Price (0 : Fin 1) (value (slots i u) v) = price H j (v u) := by
  letI := numOrder H
  intro v i d u
  unfold price
  apply congrArg (InternalHull.Price (0 : Fin 1))
  funext t
  by_cases a : t = 0
  · simp [value,slots,key,a,d]
  simp [value,slots,key,a]

#print axioms lift
#print axioms drop_code
end OmegaY.PTO.Gap.Thin.GOneRead
