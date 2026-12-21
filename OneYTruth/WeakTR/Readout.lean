import OneYTruth.Gap.CompAnswer
import OneYTruth.WeakTR.Spectrum
import OneYTruth.WeakTR.Chain

/-! Reading off the ordinal from one state with arbitrary legal responses. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Readout
open Ordinal Calibration OmegaY.PTO.Gap.Comp

variable {X : Type} [LinearOrder X] {R : ℕ → ℕ → Prop} [IsWellOrder ℕ R]
  {x : X} {s : Set ℕ} {i : ℕ}

/-- All earlier oracle receipts are weakly above the newest answer.
Transitivity lets us return any predecessor of the latter to an older query. -/
theorem charge (v : X → Ordinal.{0}) (l : ∀ x y, x < y → v x < v y)
    (h : Answer R x s) (d : ∀ j ∈ s, i = j ∨ R i j) : typein R i ≤ v x := by
  induction h generalizing i with
  | @node x s n e f g _ ih =>
    apply le_of_forall_lt
    intro o t
    obtain ⟨j,rfl⟩ := typein_surj R (t.trans (typein_lt_type R i))
    have ji := (typein_lt_typein R).mp t
    have a (m) (u : m ∈ s) : R j m := by
      rcases d m u with rfl|r
      · exact ji
      exact _root_.trans ji r
    refine (ih j (a n e) (i:=j) ?_).trans_lt (l _ _ (g _ _))
    intro k u
    exact (Set.mem_insert_iff.mp u).elim (fun r => .inl r.symm) (fun b => .inr (a k b))

theorem below (v : X → Ordinal.{0}) (l : ∀ x y, x < y → v x < v y)
    (h : ∀ i, Answer R x {i}) : type R ≤ Order.succ (v x) := by
  apply le_of_forall_lt
  intro o t
  obtain ⟨i,rfl⟩ := typein_surj R t
  exact (charge v l (h i) (i:=i) (fun _ u => .inl (Set.mem_singleton_iff.mp u).symm)).trans_lt
    (Order.lt_succ _)

open scoped Classical
noncomputable local instance : LinearOrder GeneratedExpr :=
  linearOrderOfSTO GeneratedLt

def Responds (P : Presentation) (t : GeneratedExpr) :=
  ∀ i, Answer P.lt t {i}

theorem rank_bound {P : Presentation} {t : GeneratedExpr} (h : Responds P t) :
    P.otp ≤ Order.succ (rho t) := by
  letI := P.wo
  exact below rho (fun _ _ a => (typein_lt_typein GeneratedLt).mpr a) h

/-- Number of entries and length of the extra chain can both depend on
the proof, but not on the sequence of future questions. -/
def Runnable (P : Presentation) :=
  ∃ n N : ℕ, ∀ (t : GeneratedExpr) (L : List Seed.Entry) (q : ℕ → ℕ),
    L.length = n → Seed.Ready t.val L q N → Responds P t

theorem strict {P : Presentation} (h : Runnable P) : P.otp < rho point := by
  obtain ⟨n,N,r⟩ := h
  obtain ⟨t,L,q,l,e,k⟩ := Seed.stages n N
  exact ((rank_bound (r t L q e k)).trans
    (Order.succ_le_iff.mpr (l.trans_lt (terms_strict (Nat.lt_succ_self n))))).trans_lt (term_lt _)

theorem bound {b : Bool} (c : ∀ P, Source.proves b P → Runnable P) :
    Source.pto b ≤ rho point :=
  Source.pto_le fun P h => (strict (c P h)).le

#print axioms charge
#print axioms strict
end Readout

end OneY.WeakTR
