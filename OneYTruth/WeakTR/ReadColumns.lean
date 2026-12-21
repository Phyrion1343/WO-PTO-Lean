import OneYTruth.WeakTR.TwinFormula

/-! Transfer of the exact width and the two possible top values. The successor is interpreted by the model's own program graph. -/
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
variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}
variable {P Q : (ℕ → ℕ) → Prop} {U V : (ℕ → N) → Prop}

def TermAt.lt (p : TermAt B f g) (q : TermAt B k l) :
    Claim B (fun σ => f σ < k σ) (fun σ => B.test lessIndex (g σ) (l σ)) :=
  by simpa only [standard_less] using p.rel q lessIndex

def TermAt.succ (p : TermAt B f g) (A : Source.Numbers B) :
    TermAt B (fun σ => f σ+1) (fun σ => A.raw.S (g σ)) where
  code i n := .ex n ((p.code n (n+1)).and (.rel Raw.succIndex n i))
  pure i n := by simp [Fml.Pure,p.pure]
  left σ i n t b := by
    simp (disch := omega) [Real,p.left,p.lfix,Raw.standardModel.succ_graph]
    rfl
  right σ i n t b := by simp (disch := omega) [Real,p.right,p.rfix,A.raw.succ_graph]
  lfix σ n x b := congrArg Nat.succ (p.lfix σ n x b)
  rfix σ n x b := congrArg _ (p.rfix σ n x b)

def nullAt (A : Source.Numbers B) :
    TermAt B (fun _ => 0) (fun _ => A.raw.zero) where
  code i _ := .rel Raw.zeroIndex i i
  pure _ _ := trivial
  left _ _ _ _ _ := Raw.standardModel.zero_graph _ _
  right _ _ _ _ _ := A.raw.zero_graph _ _
  lfix _ _ _ _ := rfl
  rfix _ _ _ _ := rfl

def atNum (A : Source.Numbers B) : ℕ → N
  | 0 => A.raw.zero
  | k+1 => A.raw.S (atNum A k)
def constAt (A : Source.Numbers B) (k : ℕ) :
    TermAt B (fun _ => k) (fun _ => atNum A k) :=
  match k with
  | 0 => nullAt A
  | k+1 => (constAt A k).succ A

theorem thin (m : ℕ) (i x : N) (v : B.test lessIndex x ((widthNo h m).app i)) :
    (topNo h m).eval A i x = atNum A 1 ∨ (topNo h m).eval A i x = atNum A 2 := by
  let j := variableAt B 0
  let z := variableAt B 1
  let e := j.call z (topNo h m) A
  let D := (z.lt (j.use (widthNo h m))).imp ((e.eq (constAt A 1)).or (e.eq (constAt A 2)))
  have w (i x : ℕ) (l : x < width m i) : atTop m i x = 1 ∨ atTop m i x = 2 := by
    rw [atTop_eq l]
    rcases (shape m i).tip x l with p|⟨_,_,_,q,_⟩
    · exact .inl p
    exact .inr q.top
  let τ (u : ℕ) := if u = 0 then i else x
  exact D.send h (fun σ => w _ _) τ v

theorem size (m : ℕ) (i : N) :
    (widthNo h m).app A.raw.zero = atNum A (11+m*3) := by
  let e := ((nullAt A).use (widthNo h m)).eq (constAt A (11+m*3))
  have q : width m 0 = 11+m*3 := by
    rw [width,reads]
    exact theta_width _
  exact e.send h (fun _ => q) (fun _ => i)

theorem first (i : N) : (baseNo h).app i = A.raw.zero := by
  let D := ((variableAt B 0).use (baseNo h)).eq (nullAt A)
  exact D.send h (fun _ => rfl) (fun _ => i)

#print axioms thin
#print axioms size
#print axioms first

end Internal
end Script

end OneY.WeakTR
