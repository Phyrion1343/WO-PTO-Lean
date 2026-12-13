import OneYTruth.ACA.GeoPlan
import OneYTruth.ACA.GeoCollect

/-! Finite labellings of a stage. The reflected tuple is indexed by
internal numbers. It may have nonstandard length. -/
namespace OneY.PairPTO.ACA.Geo
variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}

structure Label (M : Model N) where
  L : N → N → Prop
  R : N → N → N → N → Prop
  layer : N → Prop
  order_def : Bin M L
  atom_def : ∀ {f g h j}, Fn M f → Fn M g → Fn M h → Fn M j →
    Ad M (fun i => R (f i) (g i) (h i) (j i))
  trans : ∀ x y z, L x y → L y z → L x z
  seed : ∃ x y, L x y ∧ ∀ k, layer k → R k x x y
  weaken : ∀ k p q x y, L p q → R k q x y → R k p x y
  reflect : ∀ n c K θ β f, c < n →
    (∀ i j, i < j → j < n → L (M.atIndex f i) (M.atIndex f j)) →
    (∀ i, i < n → L (M.atIndex f i) β) → R K θ (M.atIndex f c) β →
    ∃ g, (∀ i j, i < j → j < n → L (M.atIndex g i) (M.atIndex g j)) ∧
      (∀ i, i < c → M.atIndex g i = M.atIndex f i) ∧
      (∀ i, i < n → L (M.atIndex g i) (M.atIndex f c)) ∧
      (∀ k i x y, ¬ x < i → x < y → y < n →
        R k (M.atIndex f i) (M.atIndex f x) (M.atIndex f y) →
        R k (M.atIndex g i) (M.atIndex g x) (M.atIndex g y)) ∧
      (∀ k i x, ¬ x < i → x < n →
        (k < K ∨ (k = K ∧ i < c ∧ L (M.atIndex f i) θ)) →
        R k (M.atIndex f i) (M.atIndex f x) β →
        R k (M.atIndex g i) (M.atIndex g x) (M.atIndex f c))

namespace Plan
variable {A : Plan N} {W : Label M} {L : N → N → Prop} {t f : N}

def Maps (A : Plan N) (W : Label M) (t f : N) : Prop :=
  (∀ x y, x < y → y < A.width t → W.L (M.atIndex f x) (M.atIndex f y)) ∧
  ∀ l p x y, A.edge t l p x y →
    W.R l (M.atIndex f p) (M.atIndex f x) (M.atIndex f y)

def name (A : Plan N) (M : Model N) (t f i : N) := M.atIndex f (A.pos t i)

def Ext (A : Plan N) (M : Model N) (t f g : N) :=
  ∀ i, i < A.width t → A.name M (M.S t) g i = A.name M t f i

theorem Valid.first (a : A.Valid M.S M.atIndex L W.layer) : ∃ f, A.Maps W 0 f := by
  obtain ⟨u,v,uv,init⟩ := W.seed
  obtain ⟨c,hc,_⟩ := M.append 0 0 u
  obtain ⟨f,hf,pre⟩ := M.append c (M.S 0) v
  have zero := (pre _ (M.lt_next 0)).trans hc
  have small {x y : N} (lt : x < y) (h : y < A.width 0) : x = 0 ∧ y = M.S 0 := by
    rw [a.seed] at h
    have eq := le_antisymm (M.lt_next_iff.mp h)
      ((M.next _ _).mpr (lt_of_le_of_lt (M.zero _) lt))
    rw [eq] at lt
    exact ⟨le_antisymm (M.lt_next_iff.mp lt) (M.zero _),eq⟩
  refine ⟨f,?_,?_⟩
  · intro x y lt h
    obtain ⟨rfl,rfl⟩ := small lt h
    rw [zero,hf]
    exact uv
  · intro l p x y edge
    obtain ⟨lay,px,xy,yn⟩ := a.shape _ _ _ _ _ edge
    obtain ⟨rfl,rfl⟩ := small xy yn
    rw [le_antisymm (le_of_not_gt px) (M.zero _),zero,hf]
    exact init _ lay

theorem Valid.advance (a : A.Valid M.S M.atIndex L W.layer) (w : A.Maps W t f) :
    ∃ b, A.Maps W (M.S t) b ∧ A.Ext M t f b := by
  rcases a.step t with ⟨width,eq,kept⟩ | ⟨c,u,θ,k,d,s⟩
  · exact ⟨f,⟨fun x y xy yn => w.1 x y xy (yn.trans_eq width),
      fun l p x y h => w.2 _ _ _ _ (kept l p x y h)⟩,fun i hi => congrArg _ (eq i hi)⟩
  obtain ⟨g,inc,fix,low,copy,top⟩ := W.reflect u c k (M.atIndex f θ) (M.atIndex f u) f
    s.cut (fun i j ij ju => w.1 i j ij (lt_trans ju s.valid))
    (fun i iu => w.1 i u iu s.valid) (w.2 _ _ _ _ s.pay)
  let z := fun i => if i < u then M.atIndex g i else M.atIndex f (M.atIndex d i)
  have dz : Fn M z := Fn.choose (M.idFn.lt (M.K u)) ((M.K g).idx M.idFn)
    ((M.K f).idx ((M.K d).idx M.idFn))
  obtain ⟨b,pack⟩ := M.collect dz (A.width (M.S t))
  have shift (i : N) (h : Fixed c u i) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex f (M.atIndex d i) := by
    rw [pack i ib]
    rcases h with ic|iu
    · simp [z,lt_trans ic s.cut,fix i ic,s.same i ic]
    · simp [z,iu]
  have pre (i : N) (iu : i < u) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex g i := (pack i ib).trans (if_pos iu)
  have sorted (x y : N) (xy : x < y) (yn : y < A.width (M.S t)) :
      W.L (M.atIndex b x) (M.atIndex b y) := by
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
  refine ⟨b,⟨sorted,?_⟩,?_⟩
  · intro l p x y e
    obtain ⟨_,px,xy,yn⟩ := a.shape _ _ _ _ _ e
    have xn := lt_trans xy yn
    have pn := lt_of_le_of_lt (le_of_not_gt px) xn
    by_cases yu : y < u
    · have xu := lt_trans xy yu
      rw [pre _ (lt_of_le_of_lt (le_of_not_gt px) xu) pn,pre _ xu xn,pre _ yu yn]
      exact copy _ _ _ _ px xy yu (w.2 _ _ _ _ (s.copy _ _ _ _ e yu))
    rcases s.recover _ _ _ _ e yu with ⟨old,q,pq,qn,oq,h⟩|⟨rfl,xu,du,paid,ad⟩
    · have hq := w.2 _ _ _ _ h
      rw [← shift _ oq qn,← shift _ old xn,← shift _ (.inr yu) yn] at hq
      rcases eq_or_lt_of_le (le_of_not_gt pq) with rfl|lt
      · exact hq
      · exact W.weaken _ _ _ _ _ (sorted _ _ lt qn) hq
    · rw [pre _ (lt_of_le_of_lt (le_of_not_gt px) xu) pn,pre _ xu xn,shift _ (.inr yu) yn,du]
      apply top _ _ _ px xu _ (w.2 _ _ _ _ paid)
      rcases ad with lt|⟨eq,pt⟩
      · exact .inl lt
      · have tc := le_of_not_gt (a.shape _ _ _ _ _ s.pay).2.1
        exact .inr ⟨eq,lt_of_lt_of_le pt tc,w.1 _ _ pt
          (lt_of_le_of_lt tc (lt_trans s.cut s.valid))⟩
  · intro i hi
    have ni := lt_of_lt_of_le hi (le_of_not_gt (a.mono t (M.S t) (not_lt_of_ge (M.lt_next t).le)))
    obtain ⟨h,e⟩ := s.named _ hi
    unfold name
    rw [shift _ h (a.slot _ _ ni),e]

end Plan
end OneY.PairPTO.ACA.Geo
