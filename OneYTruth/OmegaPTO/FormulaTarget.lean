import OneYTruth.OmegaPTO.FormulaFrame
import OneYTruth.OmegaPTO.FormulaOrbit

/-! Ferries the witness of the formal reflection axiom into the
nonstandard finite-stage construction and its least choice orbit. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {V : Nat → N → N → Prop} {D : Data V} (B : Frame M D)
include B

theorem Frame.target (laws : D.Laws) : Target M D.arity D.layers (V 0) D.R := by
  refine ⟨B.order_def,B.atom_def,laws.trans,?_,?_,?_⟩
  · obtain ⟨u,v,uv,t,high,start⟩ := laws.seed
    refine ⟨u,v,uv,?_⟩
    intro f l p a b h fit q lift
    have inc : Inc M (V 0) (M.S 0) f := by
      intro x y xy yl
      exact ((M.zero x).not_gt (xy.trans_le (M.lt_next_iff.mp yl))).elim
    apply laws.weaken _ _ t _ _ (B.fits laws fit lift (M.lt_next _) inc) (B.high fit lift high)
    rw [a,b]
    exact start l (B.num.symm ▸ h)
  · intro n f l p v x y inc xn fp fv less w q lift
    obtain ⟨s,ls⟩ := lift_exists M D.arity f v
    apply laws.weaken _ _ s _ _ (B.fits laws fp lift xn inc) _ (w s ls)
    rcases less with e|e
    · exact .inl (B.earlier fv xn inc lift ls e)
    · right
      simp only [Data.Equal,B.num,B.get]
      exact fun i ik => lift.eq ls ik ik (e i ik)
  · intro n c k θ f cn inc fit pay
    obtain ⟨t,lt⟩ := lift_exists M D.arity f θ
    have ax := laws.reflect n c k t (M.atIndex f n) f (M.atIndex f c)
    simp only [PairClause.Reading.Inc,PairClause.Reading.Low,Data.Inside,Data.Endpoint,
      B.num,B.get] at ax
    obtain ⟨g,gs,fix,low,inner,top⟩ := ax cn trivial
      (fun i j ij jn => inc i j ij (jn.trans (M.lt_next _)))
      (fun i h => inc i n h (M.lt_next _)) (pay t lt)
    refine ⟨g,gs,fix,low,?_,?_⟩
    · intro l p x y fp xy yn edge q lift
      obtain ⟨w,lw⟩ := lift_exists M D.arity f p
      exact inner l w q x y (xy.trans yn) yn (B.move fp (xy.trans yn) lw lift) (edge w lw)
    · intro l p x fp xn early edge q lift
      obtain ⟨w,lw⟩ := lift_exists M D.arity f p
      exact top l w q x xn (B.move fp xn lw lift)
        (early.imp_right fun h => ⟨h.1,B.earlier fit (cn.trans (M.lt_next _)) inc lw lt h.2⟩)
        (edge w lw)

theorem Frame.induction {A : Plan N} {J : N → N → Prop} (laws : D.Laws)
    (internal : A.Internal M) (v : Valid A M.S M.atIndex D.arity D.layers J)
    (ti : TI M (V 0)) : TI M J :=
  pullback (B.target laws) internal v ti

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.Frame.induction
