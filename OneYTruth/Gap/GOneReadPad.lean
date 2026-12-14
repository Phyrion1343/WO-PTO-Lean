import OneYTruth.Gap.GOneReadArray

/-! Insert anchors for the layer coordinates 0 through N, followed
by the sentinel ω. A copied tuple therefore has its data above ω. -/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}


noncomputable def wide (A : Raw (Tests V)) (N : Num V) := A.S (A.S N)

noncomputable def pad (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E)
    (N f i : Num V) : Axis H :=
  letI := numOrder H
  if i < A.S N then number H i else
  if i = A.S N then γ H else labels A e f (down H (wide A N) i)

theorem pad_point (D : PairGraph.Defines H (Digit A))
    (hi : E < a H) (list : Lists H g.val e) (N f : Num V) :
    Point H {nat} (pad A e N f) := by
  letI := numOrder H
  have x : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have b := Eval.constant (Γ := {nat (V:=V)}) H (A.S N)
  have l := (Eval.num_lt x b).fst (Axis.val (M:=H))
  have t := (Eval.num_eq x b).fst (Axis.val (M:=H))
  have z := label_point D hi list (Eval.constant H f) (down_point H (wide A N))
  apply ((l.and (number_point x)).or (l.neg.and
    ((t.and (Eval.constAxis (γ H))).or (t.neg.and z)))).congr
  rintro ⟨i,v⟩
  simp only [id_eq,pad]
  split_ifs <;> simp_all only [not_false_eq_true,not_true_eq_false,true_and,false_and,
    false_or,or_false]

theorem pad_bound (high : γ H < E) (N f i : Num V) : pad A e N f i ≤ E := by
  unfold pad
  split_ifs
  · exact ((number_lt H i).trans high).le
  · exact high.le
  exact (e _).property

theorem pad_shift (h : letI := numOrder H; KeyDecode.Numbers A)
    (N f i : Num V) : pad A e N f (shift H (wide A N) i) = labels A e f i := by
  letI := numOrder H
  have s := (h.step (A.S N)).trans_le (lower H (wide A N) i)
  rw [pad,if_neg s.not_gt,if_neg s.ne',left_inv]

theorem pad_start (h : letI := numOrder H; KeyDecode.Numbers A)
    (e : Num V ≃ Set.Iic E) (N f : Num V) :
    pad A e N f (A.S N) = γ H := by
  letI := numOrder H
  rw [pad,if_neg (lt_irrefl _),if_pos rfl]

theorem pad_mono (h : letI := numOrder H; KeyDecode.Numbers A)
    {n f : Num V}
    (up : letI := numOrder H; ∀ i, i < n → γ H < labels A e f i)
    (inc : letI := numOrder H; ∀ i j, i < j → j < n → labels A e f i < labels A e f j)
    (N : Num V) :
    letI := numOrder H
    ∀ i j, i < j → j < shift H (wide A N) n → pad A e N f i < pad A e N f j := by
  letI := numOrder H
  intro i j l b
  by_cases low : j < A.S N
  · rw [pad,if_pos (l.trans low),pad,if_pos low]
    exact l
  rcases (le_of_not_gt low).eq_or_lt with eq|pos
  · subst j
    rw [pad,if_pos l,pad_start h]
    exact number_lt H _
  have w : wide A N ≤ j := le_of_not_gt fun t => pos.not_ge ((h.lt_succ _ _).mp t)
  have eq := down_equation w
  have lt := (strict H (wide A N)).lt_iff_lt.mp (eq.trans_lt b)
  have bd := up _ lt
  have same {z} (hz : wide A N ≤ z) :
      pad A e N f z = labels A e f (down H (wide A N) z) :=
    (congrArg (pad A e N f) (down_equation hz).symm).trans (pad_shift h N f _)
  rw [same w]
  by_cases small : i < wide A N
  · rcases ((h.lt_succ (A.S N) _).mp small).lt_or_eq with less|equal
    · rw [pad,if_pos less]
      exact (number_lt H i).trans bd
    rw [equal,pad_start h]
    exact bd
  have Wi := le_of_not_gt small
  rw [same Wi]
  exact inc _ _ ((strict H (wide A N)).lt_iff_lt.mp (by rw [down_equation Wi,eq];exact l)) lt

#print axioms pad_mono
end OmegaY.PTO.Gap.Thin.GOneRead
