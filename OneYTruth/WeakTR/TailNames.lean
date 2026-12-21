import OneYTruth.WeakTR.TailCodes

/-! Arithmetic names for the full local diagram and for a step having a paid cut at or beyond a threshold. -/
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

variable {f k : (ℕ → ℕ) → ℕ} {g l : (ℕ → N) → N}
variable {p₀ q₀ : (ℕ → ℕ) → ℕ} {p₁ q₁ : (ℕ → N) → N}

noncomputable def tailCheck (m z w : ℕ) :=
  twins m z.unpair.1 z.unpair.2 w.unpair.1 w.unpair.2

theorem tailCheck_pr (m : ℕ) : PrimrecRel (tailCheck m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have u := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  exact twins_pr m (Primrec.fst.comp t) (Primrec.snd.comp t)
    (Primrec.fst.comp u) (Primrec.snd.comp u)

noncomputable def tailTestIndex (m : ℕ) :=
  (standard_names (tailCheck m) (PrimrecPred.computablePred (tailCheck_pr m)).to_re).choose

def MatchTail (A : Source.Numbers B) (m : ℕ) (i a x c : N) :=
  B.test (tailTestIndex m) (A.raw.pair i a) (A.raw.pair x c)

noncomputable def TermAt.tailTest (j : TermAt B f g) (a : TermAt B k l)
    (x : TermAt B p₀ p₁) (c : TermAt B q₀ q₁)
    (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => twins m (f σ) (k σ) (p₀ σ) (q₀ σ))
      (fun σ => MatchTail A m (g σ) (l σ) (p₁ σ) (q₁ σ)) := by
  have e : standard (tailTestIndex m) = tailCheck m :=
    (standard_names _ (PrimrecPred.computablePred (tailCheck_pr m)).to_re).choose_spec
  simpa only [e,tailCheck,MatchTail,Nat.unpair_pair] using
    (j.zip a A).rel (x.zip c A) (tailTestIndex m)


noncomputable def withinCut (m i a : ℕ) : Prop :=
  0 < width m i ∧ atPar m i 0 (width m i-1) ≠ none ∧ a ≤ rootCol m i

theorem withinCut_iff {a : ℕ} :
    withinCut m i a ↔ Inside (expr m i) a := by
  constructor
  · rintro ⟨l,s,e⟩
    have v : (expr m i).values ≠ [] := List.length_pos_iff.mp l
    rcases (shape m i).toShape.classify v with t|⟨r,c,q,_⟩|⟨c,H,p,q⟩|⟨c,_,_,_,q⟩
    · rw [atPar_eq (show width m i-1 < width m i by omega)] at s
      exact (s t).elim
    · rw [hit_col q] at e
      exact .inl ⟨r,c,e,q⟩
    · rw [rootCol,(atRoot_iff l).mpr q.hit] at e
      exact .inr ⟨c,e,q.hit⟩
    rw [rootCol,(atRoot_iff l).mpr q] at e
    exact .inr ⟨c,e,q⟩
  rintro (⟨r,c,e,q⟩|⟨c,e,q⟩)
  all_goals
    have b := left_of_hit q
    have l : 0 < width m i := by unfold width;unfold last at *;omega
    refine ⟨l,?_,by rw [rootCol,(atRoot_iff l).mpr q];exact e⟩
    rw [atPar_eq (show width m i-1 < width m i by omega)]
    change par (expr m i) 0 (last (expr m i)) ≠ none
  · have u := down (show anc (expr m i) r c (last (expr m i)) from .direct q.1) (Nat.zero_le r)
    obtain ⟨y,v⟩ := (level (word (expr m i)) 0).parent_exists 0 _ (floor_le u).2
    rw [show par (expr m i) 0 (last (expr m i)) = some y from v]
    simp
  have u := down ((shape m i).toShape.lift q).spine (Nat.zero_le _)
  obtain ⟨y,v⟩ := (level (word (expr m i)) 0).parent_exists 0 _ (floor_le u).2
  rw [show par (expr m i) 0 (last (expr m i)) = some y from v]
  simp

#print axioms withinCut_iff

end Internal
end Script

end OneY.WeakTR
