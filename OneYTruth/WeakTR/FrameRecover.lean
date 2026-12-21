import OneYTruth.WeakTR.FramePaid

/-! Every new edge is inherited, transmitted through the low seam, or pulled back through the projection of the inserted interval. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

open Seed
variable (A : Source.Numbers B)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def kept (h : ModelOf numberTruth B.test B.sets) (A : Source.Numbers B) (d u x z : N) :=
  (B.test lessIndex x d ∧ x = z) ∨
  (¬B.test lessIndex x u ∧ project h A d u (A.raw.S x) = A.raw.S z)

theorem kept_std (d u z : ℕ) (l : d < u) :
    let x := Cold.place d u z
    (x < d ∧ x = z) ∨ (¬x < u ∧ back d u (x+1) = z+1) := by
  dsimp only [Cold.place,back]
  split <;> omega

theorem frame_recover (m : ℕ) (i l k c n r y x : N) (v : (widthNo h m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c)
    (g : B.test lessIndex y (A.raw.S ((stopNo h m).eval A i (A.raw.S n))))
    (f : Leg A m i (A.raw.S n) r y x) :
    let u := (stopNo h m).eval A i n
    let d := (gateNo h m).eval A i n
    (B.test lessIndex y u ∧ Leg A m i n r y x) ∨
    (y = u ∧ B.test lessIndex r k ∧ Leg A m i n r u x) ∨
    ∃ z w, B.test lessIndex w (A.raw.S u) ∧ Leg A m i n r w z ∧
      kept h A d u x z ∧ kept h A d u y w := by
  let τ (index : ℕ) := if index = 0 then i else if index = 1 then l else if index = 2 then k else if index = 3 then c else if index = 4 then n else if index = 5 then r else if index = 6 then y else x
  let j := variableAt B 0
  let u := variableAt B 1
  let p := variableAt B 2
  let q := variableAt B 3
  let b := variableAt B 4
  let r := variableAt B 5
  let y := variableAt B 6
  let x := variableAt B 7
  let U := j.call b (stopNo h m) A
  let V := j.call (b.succ A) (stopNo h m) A
  let C := j.call b (gateNo h m) A
  let z := variableAt B 8
  let w := variableAt B 9
  let R := fun {f : (ℕ → ℕ) → ℕ} {g : (ℕ → N) → N}
      {f' : (ℕ → ℕ) → ℕ} {g' : (ℕ → N) → N} (a : TermAt B f g) (l : TermAt B f' g') =>
    ((a.lt C).and (a.eq l)).or (((a.lt U).not).and
      ((TermAt.project h C U (a.succ A) A).eq (l.succ A)))
  let D := ((j.use (widthNo h m)).eq (u.succ A)).imp ((j.pays (nullAt A) p q A m).imp
    ((y.lt (V.succ A)).imp ((j.leg (b.succ A) r y x A m).imp
      (((y.lt U).and (j.leg b r y x A m)).or
        (((y.eq U).and ((r.lt p).and (j.leg b r U x A m))).or
          ((((w.lt (U.succ A)).and ((j.leg b r w z A m).and
            ((R x z).and (R y w)))).ex 9).ex 8))))))
  refine D.send h ?_ τ v e g f
  intro σ t w
  change width m (σ 0) = σ 1+1 at t
  change atRoot m (σ 0) = some (0,σ 2,σ 3) at w
  have a := (atRoot_iff (by omega : 0 < width m (σ 0))).mp w
  intro g f
  change σ 6 < stop m (σ 0) (σ 4+1)+1 at g
  change legAt m (σ 0) (σ 4+1) (σ 5) (σ 6) = some (σ 7) at f
  rw [stop_eq a] at g
  rw [legAt_eq a] at f
  let du := Cold.finish_lt a (σ 4)
  rcases Cold.recover a (σ 4) (σ 5) (Nat.le_of_lt_succ g) f with
    ⟨t₀,u₀⟩|⟨t₀,b₀,u₀⟩|⟨z,w,_,b₀,u₀,e₀,e₁⟩
  · exact .inl ⟨t₀.trans_eq (stop_eq a _).symm,(legAt_eq a _ _ _).trans u₀⟩
  · exact .inr (.inl ⟨t₀.trans (stop_eq a _).symm,b₀,(legAt_eq a _ _ _).trans
      ((congrArg (Cold.frame a (σ 4) (σ 5)) (stop_eq a (σ 4))).trans u₀)⟩)
  have f₀ (r t : ℕ) (e : Cold.place (column a (σ 4) (σ 3)) (Cold.finish a (σ 4)) r = t) :
      let d := gate m (σ 0) (σ 4)
      let u := stop m (σ 0) (σ 4)
      (t < d ∧ t = r) ∨ (¬t < u ∧ back d u (t+1) = r+1) := by
    dsimp only
    rw [gate_eq a,stop_eq a,← e]
    exact kept_std _ _ _ du
  exact .inr (.inr ⟨z,w,Nat.lt_succ_of_le (b₀.trans_eq (stop_eq a _).symm),
    (legAt_eq a _ _ _).trans u₀,f₀ _ _ e₀,f₀ _ _ e₁⟩)

#print axioms frame_recover

end Internal
end Script

end OneY.WeakTR
