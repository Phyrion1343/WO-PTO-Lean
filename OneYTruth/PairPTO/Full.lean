import OneYTruth.PairPTO.Comparison
import OneY.PairPTO

/-!
# The full-input witness and the actual 1-Y ordinal

External ordinal comparison, independent of the syntax of a proof system.
-/
namespace OneY.PairPTO
open OneY.Numeric

def nativePorts {s : Nat} (hs : 0 < s) (n : Nat) : Ports s n where
  port m D a := ∃ f, Native.Port s 2 m D f a.val
  start := by
    obtain ⟨t,step,h⟩ := Native.Port.start hs (Nat.le_refl 2) n
    let b : GeneratedExpr := ⟨t,s+1,path_of_strictDescent step⟩
    exact ⟨b,⟨_,h⟩,(rho_lt_iff b (seedWord (s+1))).mpr step⟩
  run := by
    rintro m D a l E ⟨f,rep⟩ round _
    obtain ⟨g,t,step,h⟩ := Native.port_run hs (Nat.le_refl _) rep round
    obtain ⟨k,path⟩ := a.property
    exact ⟨⟨t,k,path.trans (path_of_strictDescent step)⟩,⟨g,h⟩,step⟩

theorem round_accessible {s : Nat} (hs : 0 < s) (n : Nat) :
    Acc (fun a b : Nat × Scores => Scores.Round s b.1 b.2 a.1 a.2)
      (n, Scores.initial) :=
  geometric_accessible hs n OneYTruth.WellOrdering.expansion_wellFounded

instance sourceOrder (r : Nat) : IsWellOrder (Source.Point r) Source.lt :=
  (Layout.simulation r).wellOrder (nativePorts (by omega) 8) (by omega)

noncomputable def fullType (r : Nat) : Ordinal.{0} := Ordinal.type (@Source.lt r)

theorem fullType_bounds (r : Nat) :
    seedRank r ≤ fullType r ∧ fullType r < seedRank (r+3) :=
  ⟨(Source.pair r).seedRank_le,
    (Layout.simulation r).strict_bound (nativePorts (by omega) 8) (by omega)⟩

theorem fullType_lub : IsLUB (Set.range fun n => fullType (n+1)) alpha := by
  obtain ⟨_,lub⟩ := pair_order_lub (fun _ => nativePorts (by omega) 8)
  exact lub

theorem upper_of_embedding {X : Type} {lt : X → X → Prop} [IsWellOrder X lt]
    {r : Nat} (e : lt ↪r (@Source.lt r)) : Ordinal.type lt < seedRank (r+3) :=
  lt_of_le_of_lt e.ordinal_type_le (fullType_bounds r).2

end OneY.PairPTO
#print axioms OneY.PairPTO.round_accessible
#print axioms OneY.PairPTO.fullType_bounds
#print axioms OneY.PairPTO.fullType_lub
