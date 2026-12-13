import TBMS.PTO.FormulaOrbit
import TBMS.PTO.FormulaRaw
import OneYTruth.ACA.RawInstance

/-! Restrict a reflection witness to a definable embedded level order.
An internally finite range has a single internal numerical bound. -/
namespace TBMS.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {W : Nat → N → N → Prop} {Q L E : N → Prop}
  {U : N → N → Prop} {e : N → N}

theorem bound (de : Fn M e) (n : N) :
    ∃ m, ∀ i, i < n → e i < m := by
  have test : Ad M (fun k => ∃ m, ∀ i, i < k → e i < m) := by
    apply M.ex (p := fun k m => ∀ i, i < k → e i < m)
    intro u v hu hv
    apply M.all (p := fun j i => i < u j → e i < v j)
    intro j i hj hi
    exact (hi.lt (hu.comp hj)).imp ((de.comp hi).lt (hv.comp hj))
  refine M.ind test ⟨0,fun i h => (not_lt_of_ge (M.zero i) h).elim⟩ ?_ n
  rintro j ⟨m,h⟩
  refine ⟨max m (M.S (e j)),fun i l => ?_⟩
  rcases M.cleave l with lt | rfl
  · exact (h i lt).trans_le (le_max_left _ _)
  · exact (M.lt_next _).trans_le (le_max_right _ _)

theorem target (R : RawModel W) (hl : Ad R.M L) (he : Ad R.M E)
    (laws : Matrix.Laws (data R.toRaw L E Q))
    (de : Fn R.M e) (le : ∀ x y, U x y → decode W Q (e x) (e y)) :
    Nonempty (Target R.M U (decode W L) (fun i => Matrix.R (data R.toRaw L E Q) (e i))) := by
  obtain ⟨p,z,pz,init⟩ := laws.seed
  refine ⟨⟨p,z,?_,?_,laws.trans,pz,fun _ => init _,?_,fun _ => laws.path _,?_⟩⟩
  · intro f g df dg
    apply (hl.subst (df.pair dg)).of_eq
    intro i
    rw [← R.p]
    exact (decode_eq R.toRaw L _ _).symm
  · intro f g h df dg dh
    apply (he.subst ((de.comp df).pair (dg.pair dh))).of_eq
    intro i
    rw [← R.p]
    exact (decode_eq R.toRaw E _ _).symm
  · intro i j x y ij
    exact laws.weaken _ _ _ _ (le i j ij)
  · intro n c m θ β f cn inc low pay
    obtain ⟨u,lim⟩ := bound de m
    have num : language W L E Q 2 = (· < ·) := R.less
    have get : (data R.toRaw L E Q).val = R.M.atIndex := funext fun _ => funext fun _ => R.get _ _
    have ax := laws.reflect n c u (e θ) β f (R.M.atIndex f c)
    simp only [PairClause.Reading.Inc,PairClause.Reading.Low,Matrix.Inside,Matrix.Endpoint,
      num,get] at ax
    obtain ⟨g,gs,fix,lo,inner,top⟩ := ax cn trivial inc low pay
    refine ⟨g,gs,fix,lo,?_,?_⟩
    · exact fun i x y im => inner (e i) x y (lim _ im)
    · exact fun i x im xn q => top (e i) x (lim _ im) xn (le _ _ q)

end TBMS.PTO.Sentence.Local
#print axioms TBMS.PTO.Sentence.Local.target
