import TBMS.PTO.FormulaPlan

namespace TBMS.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}

structure Target (M : Model N) (Q L : N → N → Prop) (R : N → N → N → Prop) where
  p : N
  E : N
  order_def : Bin M L
  atom_def : ∀ {f g h}, Fn M f → Fn M g → Fn M h →
    Ad M (fun i => R (f i) (g i) (h i))
  trans : ∀ x y z, L x y → L y z → L x z
  lt : L p E
  seed : ∀ i, R i p E
  weaken : ∀ i j x y, Q i j → R j x y → R i x y
  path : ∀ i x y z, R i x y → R i y z → R i x z
  reflect : ∀ n c m θ β f, c < n →
    (∀ i j, i < j → j < n → L (M.atIndex f i) (M.atIndex f j)) →
    (∀ i, i < n → L (M.atIndex f i) β) → R θ (M.atIndex f c) β →
    ∃ g, (∀ i j, i < j → j < n → L (M.atIndex g i) (M.atIndex g j)) ∧
      (∀ i, i < c → M.atIndex g i = M.atIndex f i) ∧
      (∀ i, i < n → L (M.atIndex g i) (M.atIndex f c)) ∧
      (∀ i x y, i < m → x < n → y < n →
        R i (M.atIndex f x) (M.atIndex f y) → R i (M.atIndex g x) (M.atIndex g y)) ∧
      (∀ i x, i < m → x < n → Q i θ →
        R i (M.atIndex f x) β → R i (M.atIndex g x) (M.atIndex f c))

variable {A : Plan N} {Q L J : N → N → Prop} {R : N → N → N → Prop} {t f : N}
  (W : Target M Q L R)

def Maps (W : Target M Q L R) (A : Plan N) (t f : N) : Prop :=
  (∀ x y, x < y → y < A.width t → L (M.atIndex f x) (M.atIndex f y)) ∧
  (∀ l p x y, A.edge t l p x y → R l (M.atIndex f x) (M.atIndex f y)) ∧
  A.name M t f 0 = W.p ∧ A.name M t f (M.S 0) = W.E

include W
theorem Valid.first (a : Valid A M.S M.atIndex Q J) : ∃ f, Maps W A 0 f := by
  let u := W.p
  let v := W.E
  obtain ⟨c,hc,_⟩ := M.append 0 0 u
  obtain ⟨f,hf,pre⟩ := M.append c (M.S 0) v
  have zero := (pre _ (M.lt_next 0)).trans hc
  have small {x y : N} (lt : x < y) (h : y < A.width 0) : x = 0 ∧ y = M.S 0 := by
    rw [a.seed] at h
    have eq := le_antisymm (M.lt_next_iff.mp h)
      ((M.next _ _).mpr (lt_of_le_of_lt (M.zero _) lt))
    rw [eq] at lt
    exact ⟨le_antisymm (M.lt_next_iff.mp lt) (M.zero _),eq⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x y lt h
    obtain ⟨rfl,rfl⟩ := small lt h
    rw [zero,hf]
    exact W.lt
  · intro l p x y edge
    obtain ⟨_,xy,yn⟩ := a.shape _ _ _ _ _ edge
    obtain ⟨rfl,rfl⟩ := small xy yn
    rw [zero,hf]
    exact W.seed _
  · unfold Plan.name
    rw [a.pos0,zero]
  · unfold Plan.name
    rw [a.pos1,hf]

theorem Valid.advance (a : Valid A M.S M.atIndex Q J) (w : Maps W A t f) :
    ∃ b, Maps W A (M.S t) b ∧ A.Ext M t f b := by
  obtain ⟨c,u,θ,d,s⟩ := a.step t
  obtain ⟨g,inc,fix,low,copy,top⟩ := W.reflect u c (A.width (M.S t)) θ (M.atIndex f u) f
    s.cut (fun i j ij ju => w.1 i j ij (lt_trans ju s.valid))
    (fun i iu => w.1 i u iu s.valid) (w.2.1 _ _ _ _ s.pay)
  let z := fun i => if i < u then M.atIndex g i else M.atIndex f (M.atIndex d i)
  have dz : Fn M z := Fn.choose (M.idFn.lt (M.K u)) ((M.K g).idx M.idFn)
    ((M.K f).idx ((M.K d).idx M.idFn))
  obtain ⟨b,pack⟩ := M.collect dz (A.width (M.S t))
  have shift (i : N) (h : Plan.Fixed c u i) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex f (M.atIndex d i) := by
    rw [pack i ib]
    rcases h with ic|iu
    · simp [z,lt_trans ic s.cut,fix i ic,s.same i ic]
    · simp [z,iu]
  have pre (i : N) (iu : i < u) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex g i := (pack i ib).trans (if_pos iu)
  have sorted (x y : N) (xy : x < y) (yn : y < A.width (M.S t)) :
      L (M.atIndex b x) (M.atIndex b y) := by
    have xn := lt_trans xy yn
    by_cases yu : y < u
    · rw [pre _ (lt_trans xy yu) xn,pre _ yu yn]
      exact inc _ _ xy yu
    rw [shift _ (.inr yu) yn]
    have hy := s.after y yu yn
    by_cases xu : x < u
    · rw [pre _ xu xn]
      rcases eq_or_lt_of_le (le_of_not_gt hy.1) with e|l
      · rw [← e]
        exact low x xu
      · exact W.trans _ _ _ (low x xu) (w.1 _ _ l hy.2)
    · rw [shift _ (.inr xu) xn]
      exact w.1 _ _ (s.sorted x y xu xy yn) hy.2
  have ext : A.Ext M t f b := by
    intro i hi
    have ni := lt_of_lt_of_le hi (le_of_not_gt (a.mono t (M.S t) (not_lt_of_ge (M.lt_next t).le)))
    obtain ⟨h,e⟩ := s.named _ hi
    unfold Plan.name
    rw [shift _ h (a.slot _ _ ni),e]
  have one : M.S 0 < A.width t := by
    have start := le_of_not_gt (a.mono 0 t (not_lt_of_ge (M.zero _)))
    rw [a.seed] at start
    exact lt_of_lt_of_le (M.lt_next _) start
  refine ⟨b,⟨sorted,?_,(ext _ ((M.lt_next _).trans one)).trans w.2.2.1,
    (ext _ one).trans w.2.2.2⟩,ext⟩
  intro i p x y e
  obtain ⟨ib,xy,yn⟩ := a.shape _ _ _ _ _ e
  have xn := lt_trans xy yn
  rcases s.recover _ _ _ _ e with ⟨yu,old⟩|⟨rfl,xu,du,old,q⟩|⟨fx,fy,other⟩
  · have xu := lt_trans xy yu
    rw [pre _ xu xn,pre _ yu yn]
    exact copy _ _ _ ib xu yu (w.2.1 _ _ _ _ old)
  · rw [pre _ xu xn,shift _ (.inr (lt_irrefl _)) yn,du]
    exact top _ _ ib xu q (w.2.1 _ _ _ _ old)
  · rw [shift _ fx xn,shift _ fy yn]
    rcases other with ⟨j,ij,old⟩ | ⟨z,a,b⟩ | ⟨x0,y1⟩
    · have o := w.2.1 _ _ _ _ old
      rcases ij with rfl|q
      · exact o
      · exact W.weaken _ _ _ _ q o
    · exact W.path _ _ _ _ (w.2.1 _ _ _ _ a) (w.2.1 _ _ _ _ b)
    · rw [x0,y1]
      change R i (A.name M t f 0) (A.name M t f (M.S 0))
      rw [w.2.2.1,w.2.2.2]
      exact W.seed _

end TBMS.PTO.Sentence.Local
#print axioms TBMS.PTO.Sentence.Local.Valid.advance

