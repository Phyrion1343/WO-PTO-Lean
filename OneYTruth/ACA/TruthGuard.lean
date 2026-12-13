import OneYTruth.ACA.CertifiedFormula
import OneYTruth.ACA.RawBridge
import OneYTruth.ACA.Eliminate

/-! Removing a finite amount of true arithmetic by changing the
presentation of the order. The set domain D in this argument may
contain more predicates than those definable from a single set. -/
namespace OneY.PairPTO.ACA.Second
open Calibration

theorem truthGuard_of_relations (rel : Raw.Relations) : TruthGuard := by
  intro s hs u A a
  obtain ⟨Q,p,⟨g,t⟩,r⟩ := Raw.finite_check rel s hs Raw.PR.id
  have test := p.pre (Raw.PR.id.pair Raw.PR.zero)
  have facts : Raw.AllFacts s standard := fun _ h => (u h).2
  obtain ⟨T,le,v⟩ := Raw.bridge A a test ⟨g,fun x m => t x _ m facts⟩
  refine ⟨T,le,?_⟩
  intro N i W D m ind Y hy prog
  obtain ⟨O,order,z,succ,pred⟩ := m.raw
  obtain ⟨l,zero,R,hR⟩ := RawModel.of_raw O order z succ pred (m.ti_with hy)
  have ti : Geo.TI R.M (W (indexOf T.index)) := by
    apply v R
    rintro ⟨f,_,path⟩
    have all : Raw.AllFacts s W := by
      apply r R f R.zero
      intro k
      obtain ⟨x,q,b,c⟩ := path k
      exact ⟨x,b,c,q⟩
    have good : ∀ p ∈ s, Valid W D p := by
      intro p h ρ η _
      exact (p.forget_real (u h).1 W D (fun _ => False) ρ η).mpr (all p h ρ)
    intro Z hz
    rw [Geo.Ad,hR] at hz
    exact ind good Z (m.closed hy hz)
  have y : Geo.Ad R.M Y := by
    rw [Geo.Ad,hR]
    exact Definable.predicate W Y
  exact ti Y y prog

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.truthGuard_of_relations
