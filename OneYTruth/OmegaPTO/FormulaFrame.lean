import OneYTruth.OmegaPTO.FormulaLabel
import OneYTruth.OmegaPTO.FormulaReading

/-! Reading the hypothesis of the internal embedding lemma from the
two-sorted axiom. The proof never identifies the witness order with
the ordinary order of the number sort. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {V : Nat → N → N → Prop} {D : Data V} {n f g p q v w i j x y : N}

structure Frame (M : Model N) (D : Data V) : Prop where
  num : V 2 = (· < ·)
  z : D.z = 0
  s : D.S = M.S
  get : D.val = M.atIndex
  order_def : Bin M (V 0)
  atom_def : ∀ {f g h j}, Fn M f → Fn M g → Fn M h → Fn M j →
    Ad M (fun i => D.R (f i) (g i) (h i) (j i))

namespace Frame
variable (B : Frame M D)
include B

theorem move (a : Fits M.S M.atIndex D.arity p x) (l : x < n)
    (b : Lift M D.arity f p q) (c : Lift M D.arity g p w) : D.Move n f g q w := by
  simp only [Data.Move,Data.Carry,B.num,B.s,B.z,B.get]
  intro i ik
  rcases (a i ik).1 with z|⟨v,e,h⟩
  · exact .inl ⟨(b i ik).1 z,(c i ik).1 z⟩
  · exact .inr ⟨v,(le_of_not_gt h).trans_lt l,(b i ik).2 v e,(c i ik).2 v e⟩

theorem finite (a : Fits M.S M.atIndex D.arity p x)
    (b : Lift M D.arity f p q) (ik : i < D.arity) :
    (D.z = M.atIndex q i ∧ 0 = M.atIndex p i) ∨
      ∃ z, z ≤ x ∧ D.S (M.atIndex f z) = M.atIndex q i ∧ M.S z = M.atIndex p i := by
  rw [B.z,B.s]
  rcases (a i ik).1 with z|⟨v,e,h⟩
  · exact .inl ⟨(b i ik).1 z,z⟩
  · exact .inr ⟨v,le_of_not_gt h,(b i ik).2 _ e,e⟩

theorem fits (laws : D.Laws) (a : Fits M.S M.atIndex D.arity p x)
    (b : Lift M D.arity f p q) (l : x < n) (inc : Inc M (V 0) n f) :
    D.Fits q (M.atIndex f x) := by
  simp only [Data.Fits,B.num,B.get]
  intro i ik
  constructor
  · rcases B.finite a b ik with ⟨z,_⟩|⟨v,h,u,_⟩
    · exact .inl z
    · exact .inr ⟨_,u,h.eq_or_lt.imp (congrArg _) (fun lt => inc _ _ lt l)⟩
  · rintro j ji ⟨u,h,z⟩
    rcases B.finite a b ik with ⟨e,_⟩|⟨v,hv,g,ev⟩
    · rw [← e,B.z,B.s] at h
      exact nz M u h
    rw [← g,B.s] at h
    obtain rfl := inj M h
    have jk := ji.trans ik
    have no := (a i ik).2 j ji
    rcases B.finite a b jk with ⟨_,e⟩|⟨w,hw,t,ew⟩
    · exact no ⟨_,ev,.inl e⟩
    rcases z with e|⟨d,e,lt⟩
    · rw [← t,B.z,B.s] at e
      exact nz M _ e.symm
    rw [← t,B.s] at e
    obtain rfl := inj M e
    rcases lt_trichotomy v w with vw|rfl|wv
    · exact no ⟨_,ev,.inr ⟨_,ew,vw⟩⟩
    · exact laws.irrefl _ lt
    · exact laws.irrefl _ (laws.trans _ _ _ lt (inc _ _ wv (hv.trans_lt l)))

theorem earlier (a : Fits M.S M.atIndex D.arity v x) (l : x < n)
    (inc : Inc M (V 0) n f) (b : Lift M D.arity f p q)
    (c : Lift M D.arity f v w) (e : Earlier M.S M.atIndex D.arity p v) :
    D.Earlier q w := by
  simp only [Data.Earlier,Data.Lt,B.num,B.z,B.s,B.get]
  obtain ⟨i,ik,⟨u,hu,h⟩,pre⟩ := e
  refine ⟨i,ik,⟨_,(b i ik).2 u hu,?_⟩,fun j ji =>
    b.eq c (ji.trans ik) (ji.trans ik) (pre j ji)⟩
  rcases h with z|⟨d,hd,t⟩
  · exact .inl ((c i ik).1 z)
  · exact .inr ⟨_,(c i ik).2 d hd,inc _ _ t ((coord_bound a ik hd).trans_lt l)⟩

theorem high (a : Fits M.S M.atIndex D.arity p x)
    (b : Lift M D.arity f p q) (h : D.High w) : D.Earlier q w ∨ D.Equal q w := by
  simp only [Data.Earlier,Data.Equal,B.num,B.get]
  simp only [Data.High,B.num,B.get] at h
  by_cases e : ∀ i, i < D.arity → M.atIndex q i = M.atIndex w i
  · exact .inr e
  push Not at e
  let pred := fun i => i < D.arity ∧ M.atIndex q i ≠ M.atIndex w i
  have d : Ad M pred := (M.idFn.lt (M.K _)).and
    ((((M.K q).idx M.idFn).eq ((M.K w).idx M.idFn)).neg)
  obtain ⟨i,⟨ik,neq⟩,least⟩ := M.least d e
  refine .inl ⟨i,ik,?_,fun j ji => by_contra fun neq =>
    ji.not_ge (least j ⟨ji.trans ik,neq⟩)⟩
  rcases B.finite a b ik with ⟨z,_⟩|⟨v,_,u,_⟩
  · exact (neq (z.symm.trans (h i ik))).elim
  · exact ⟨_,u,.inl (h i ik)⟩

end Frame
end OmegaY.PTO.Sentence.Local
