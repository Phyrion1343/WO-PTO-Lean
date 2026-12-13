import OneY.PairPTO.Simulation
import OneY.PairPTO.Geometric

/-! Well-foundedness via actual 1-Y descent. Ordinals in OneYTruth.PairPTO. -/
namespace OneY.PairPTO
open Numeric

theorem geometric_accessible {s : Nat} (hs : 0 < s) (n : Nat) (wf : WellFounded Step) :
    Acc (fun a b : Nat × Scores => Scores.Round s b.1 b.2 a.1 a.2)
      (n, Scores.initial) := by
  obtain ⟨t,_,h⟩ := Native.Port.start hs (Nat.le_refl 2) n
  suffices ∀ (v : ZeroY.Expr) (m : Nat) (D : Scores) (f : Nat → Nat), Native.Port s 2 m D f v →
      Acc (fun a b : Nat × Scores => Scores.Round s b.1 b.2 a.1 a.2) (m,D) from
    this t _ _ _ h
  intro v
  induction v using wf.transGen.induction with
  | h v ih =>
    intro m D f rep
    constructor
    rintro ⟨l,E⟩ q
    obtain ⟨g,w,d,p⟩ := Native.port_run hs (Nat.le_refl _) rep q
    exact ih w d l E g p

theorem source_wellFounded (r : Nat) (wf : WellFounded Step) :
    WellFounded (@Source.lt r) := by
  let P := Layout.simulation r
  let R := fun a b : Nat × Scores => Scores.Round (r+2) b.1 b.2 a.1 a.2
  have aux : ∀ b, Acc R b → ∀ z, b.1 = z+1 → ∀ t x, P.Mark x t z b.2 → Acc Source.lt x := by
    intro b acc
    induction acc with
    | intro b _ ih =>
      intro z e t x mark
      constructor
      intro y lt
      obtain ⟨u,w,F,q,p⟩ := source_to_round mark lt
      exact ih (w+1,F) (show Scores.Round (r+2) b.1 b.2 (w+1) F by rw [e]; exact q)
        w rfl u y p
  have top := aux (7,Scores.initial) (geometric_accessible (by omega) 7 wf)
    6 rfl 0 _ P.initial
  constructor
  intro x
  rcases Source.right_top x with e | h
  · exact e.symm ▸ top
  · exact top.inv h

end OneY.PairPTO
#print axioms OneY.PairPTO.Native.port_run
#print axioms OneY.PairPTO.source_wellFounded
