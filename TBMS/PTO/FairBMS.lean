import TBMS.PTO.Tower
import OneYTruth.OmegaPTO.ZeroExact

/-! Restrict an ω-indexed static diagram to finitely many levels and
read each as one band with a nullary key. This places the entire BMS
scale below the second fair iterate. -/
namespace TBMS.PTO
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section

def Static.nullary {X : Type} [LinearOrder X]
    (W : Static (· < ·) ((· < ·) : X → X → Prop)) (r : Nat) : OmegaY.PTO.Bands 0 r X where
  R i _ x y := i < r ∧ W.edge i x y
  p := W.p
  E := W.E
  lt := W.lt
  valid := by
    rintro i q x y ⟨l,a⟩
    exact ⟨l,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,W.valid a⟩
  weaken := fun a _ _ => a
  initial := fun i l => ⟨l,W.initial i⟩
  reflect := by
    intro n f c i q u m b a
    obtain ⟨g,s,h,z,k,v⟩ := W.reflect f c (Finset.range r) (fun _ _ l => m l) b a.2
    refine ⟨g,fun {_ _} => s _ _,h,z,?_,?_⟩
    · exact fun j _ x y t => ⟨t.1,k j (Finset.mem_range.mpr t.1) x y t.2⟩
    · intro j p x l t
      have lt : j < i := l.elim id fun d => (d.2.ne (Subsingleton.elim _ _)).elim
      exact ⟨t.1,v j (Finset.mem_range.mpr t.1) lt x t.2⟩

theorem Static.bms {X : Type} {R : X → X → Prop} [w : IsWellOrder X R] [Countable X]
    (W : Static (· < ·) R) : seedRank 2 ≤ type R := by
  rw [← OmegaY.PTO.Zero.exact_scale]
  apply (OmegaY.PTO.scale_lub 0).2
  rintro _ ⟨r,rfl⟩
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT X := ⟨w.wf⟩
  exact (W.nullary (r+1)).minimal

namespace Tower

theorem bms_bound : seedRank 2 ≤ rank 1 := by
  letI : IsWellOrder Nat (Fair.Lt (· < ·)) := wo 1
  exact (Fair.witness (· < ·)).bms

theorem bms_lt : seedRank 2 < delta := bms_bound.trans_lt (below 1)

end Tower
end
end TBMS.PTO
#print axioms TBMS.PTO.Tower.bms_lt
