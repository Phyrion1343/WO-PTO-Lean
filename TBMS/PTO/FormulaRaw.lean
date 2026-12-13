import TBMS.PTO.FormulaTower
import TBMS.PTO.Levels

namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second Function Raw

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : Nat → N} {η : Nat → N → Prop} {P : N → Prop}

def data (A : Raw W) (L E Q : N → Prop) : PairClause.Reading (language W L E Q) where
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  get := funext fun x => funext fun y => propext ((A.lookup_graph x y).trans eq_comm)

theorem decode_eq (A : Raw W) (L : N → Prop) (x y : N) :
    decode W L x y ↔ L (A.pair x y) := by
  simp only [decode,A.fst_graph,A.snd_graph]
  constructor
  · rintro ⟨z,rfl,rfl,a⟩
    rwa [A.pair_unpair]
  · exact fun h => ⟨_,(A.left_pair x y).symm,(A.right_pair x y).symm,h⟩

theorem graph_set (A : Raw W) [Nonempty N] (P : N → Prop) (i : Nat) :
    ∃ L, Definable W P L ∧ decode W L = W i := by
  have dl := Definable₂.rel W P fstIndex
  have dr := Definable₂.rel W P sndIndex
  rw [show W fstIndex = fun x y => A.left x = y from
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm)] at dl
  rw [show W sndIndex = fun x y => A.right x = y from
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)] at dr
  refine ⟨_,(Definable₂.rel W P i).pre dl dr,?_⟩
  funext x y
  apply propext
  rw [decode_eq A]
  simp [A.left_pair,A.right_pair]

def entry (f i : Nat) := Raw.standardModel.lookup (Nat.pair f i)

theorem entry_surj (n : Nat) (v : Fin n → Nat) :
    ∃ f : Nat, ∀ i : Fin n, entry f i.val = v i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,s⟩ := ih (fun i => v i.castSucc)
    have a := Raw.standardModel.append f n (v (Fin.last n))
    rw [standard_less] at a
    obtain ⟨g,last,keep⟩ := a
    refine ⟨g,?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => exact last
    | cast i => exact (keep _ i.isLt).trans (s i)


abbrev std (L E Q : Nat → Prop) := data standardModel L E Q
variable {L E Q : Nat → Prop}
theorem value_nat : (std L E Q).val = entry := rfl
theorem num_order : language standard L E Q 2 = (fun x y => x < y) := standard_less

def vec (n f : Nat) := fun i : Fin n => entry f i.val
theorem vec_surj {n : Nat} (f : Fin n → Nat) : ∃ a, vec n a = f := by
  obtain ⟨a,v⟩ := entry_surj n f
  exact ⟨a,funext v⟩

theorem increasing (n f : Nat) :
    (std L E Q).Inc n f ↔ ∀ i j : Fin n, i < j → decode standard L (vec n f i) (vec n f j) := by
  simp only [PairClause.Reading.Inc,num_order]
  exact ⟨fun h i j p => h i.val j.val p j.isLt,
    fun h i j ij jn => h ⟨i,ij.trans jn⟩ ⟨j,jn⟩ ij⟩

theorem low (n f b : Nat) :
    (std L E Q).Low n f b ↔ ∀ i : Fin n, decode standard L (vec n f i) b := by
  simp only [PairClause.Reading.Low,num_order]
  exact ⟨fun h i => h i.val i.isLt, fun h i l => h ⟨i,l⟩⟩

theorem law_of_static (T : Static (decode standard Q) (decode standard L))
    (o : IsStrictTotalOrder Nat (decode standard L))
    (ed : ∀ i x y, Matrix.R (std L E Q) i x y ↔ T.edge i x y) :
    Matrix.Laws (std L E Q) := by
  letI := o
  refine ⟨o.irrefl,o.trans,fun x y => trichotomous_of (decode standard L) x y,⟨T.p,T.E,T.lt,
    fun i => (ed _ _ _).mpr (T.initial i)⟩,?_,?_,?_,?_⟩
  · exact fun i x y h => T.valid ((ed i x y).mp h)
  · exact fun i j x y h q => (ed _ _ _).mpr (T.weaken ((ed _ _ _).mp q) h)
  · exact fun i x y z p q => (ed _ _ _).mpr (T.trans ((ed _ _ _).mp p) ((ed _ _ _).mp q))
  intro n c m θ b f z cn eq inc lo ctrl
  subst z
  rw [num_order] at cn
  obtain ⟨g,mn,l,fix,inner,outer⟩ := T.reflect (vec n f) ⟨c,cn⟩ (Finset.range m)
    ((increasing _ _).mp inc) ((low _ _ _).mp lo) ((ed _ _ _).mp ctrl)
  obtain ⟨w,rfl⟩ := vec_surj g
  refine ⟨w,(increasing _ _).mpr mn,?_,(low _ _ _).mpr l,?_,?_⟩
  · intro i ic
    rw [num_order] at ic
    exact fix ⟨i,ic.trans cn⟩ ic
  · intro i x y im xn yn h
    rw [num_order] at im xn yn
    exact (ed _ _ _).mpr (inner i (Finset.mem_range.mpr im) ⟨x,xn⟩ ⟨y,yn⟩ ((ed _ _ _).mp h))
  · intro i x im xn lt h
    rw [num_order] at im xn
    exact (ed _ _ _).mpr (outer i (Finset.mem_range.mpr im) lt ⟨x,xn⟩ ((ed _ _ _).mp h))

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.law_of_static
