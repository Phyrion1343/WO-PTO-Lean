import OneYTruth.Gap.Placement
import OneYTruth.Gap.Schemes

/-!
# The uniform block parameter of G_k (§§8–10)

The block index is a variable of an arbitrary linear order. There is
no external finite enumeration of its elements. The dimension k is
external and fixed. Neither this encoding nor the pullback of a recursion
requires external well-foundedness of the internal index order.
-/
namespace OmegaY.PTO.Gap.Uniform
open Ordinal OneY.PairPTO.Calibration
variable {N O : Type} [LinearOrder N] [LinearOrder O] {k : ℕ}

abbrev Address (N O : Type) (k : ℕ) := Lex (N × Lex (Fin k → O))

def digits (cast : N → O) (x : Address N O k) : Fin (k+1) → O :=
  Fin.cons (α := fun _ => O) (cast (ofLex x).1) (ofLex (ofLex x).2)

theorem digits_order {cast : N → O} (emb : StrictMono cast) :
    StrictMono (fun x : Address N O k => toLex (digits cast x)) := by
  intro x y l
  rcases Prod.Lex.lt_iff.mp l with h | ⟨eq,i,pre,h⟩
  · refine ⟨0,fun j hj => ((Fin.not_lt_zero j) hj).elim,?_⟩
    simpa only [Pi.toLex_apply,digits,Fin.cons_zero] using emb h
  · refine ⟨i.succ,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => intro _; simp only [Pi.toLex_apply,digits,Fin.cons_zero,eq]
      | succ j =>
        intro hj
        simp only [Pi.toLex_apply,digits,Fin.cons_succ]
        exact pre j (Fin.succ_lt_succ_iff.mp hj)
    · simp only [Pi.toLex_apply,digits,Fin.cons_succ]
      exact h

/-- Abstract form of ordinal addition. The accumulator is nondecreasing
and strictly increasing in the incoming digit at each fixed prefix. -/
structure Accum (O : Type) [LinearOrder O] where
  start : O
  add : O → O → O
  grows : ∀ u v, u ≤ add u v
  strict : ∀ u, StrictMono (add u)

namespace Accum
variable (A : Accum O)

def fold (v : Fin k → O) : ℕ → O
  | 0 => A.start
  | n+1 => if h : n < k then A.add (fold v n) (v ⟨n,h⟩) else fold v n

def sums (v : Fin k → O) (i : Fin k) : O := A.fold v (i.val + 1)

theorem legal (v : Fin k → O) : Monotone (A.sums v) := by
  have m : Monotone (A.fold v) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [fold]
    split
    · exact A.grows _ _
    · exact le_rfl
  exact fun _ _ e => m (Nat.succ_le_succ e)

theorem inc {v w : Fin k → O} (l : toLex v < toLex w) :
    toLex (A.sums v) < toLex (A.sums w) := by
  obtain ⟨i,pre,h⟩ := l
  have eq (j : ℕ) (hj : j ≤ i.val) : A.fold v j = A.fold w j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ok : j < k := (Nat.lt_of_succ_le hj).trans i.isLt
      simp only [fold,dif_pos ok,ih (Nat.le_of_succ_le hj)]
      rw [show v ⟨j,ok⟩ = w ⟨j,ok⟩ from pre _ (Nat.lt_of_succ_le hj)]
  refine ⟨i,fun j hj => eq _ (Nat.succ_le_of_lt hj),?_⟩
  change A.fold v (i.val+1) < A.fold w (i.val+1)
  rw [fold,fold,dif_pos i.isLt,dif_pos i.isLt,eq i.val le_rfl]
  exact A.strict _ h

variable {X : Type} [LinearOrder X]

def stage (cast : N → O) (rank : O → X) (x : Address N O k) :
    Lex (Fin (k+1) → X) :=
  toLex (rank ∘ A.sums (digits cast x))

omit [LinearOrder N] in
theorem stage_legal {rank : O → X} (hr : StrictMono rank)
    (cast : N → O) (x : Address N O k) :
    Monotone (ofLex (A.stage cast rank x)) :=
  hr.monotone.comp (A.legal _)

theorem stage_order {cast : N → O} {rank : O → X} (hc : StrictMono cast)
    (hr : StrictMono rank) : StrictMono (A.stage (k:=k) cast rank) := by
  intro x y h
  obtain ⟨i,pre,l⟩ := A.inc (digits_order hc h)
  exact ⟨i,fun j hj => congrArg rank (pre j hj),hr l⟩

end Accum

/-! Pullback of the whole strict history. The off-image clauses never
need to be queried. No monotonicity of the recursion body is used. -/
variable {I J Z : Type} [LinearOrder I] [LinearOrder J]

def prev (R : I → Z → Prop) (i : I) : I → Z → Prop := fun y z => y < i ∧ R y z

def translate (e : I → J) (F : I → Z → (I → Z → Prop) → Prop)
    (j : J) (z : Z) (H : J → Z → Prop) : Prop :=
  ∃ i, e i = j ∧ F i z (fun y w => H (e y) w)

theorem pullback {e : I → J} (he : StrictMono e)
    (F : I → Z → (I → Z → Prop) → Prop) (R : J → Z → Prop)
    (sol : ∀ i z, R (e i) z ↔ translate e F (e i) z (prev R (e i))) :
    ∀ i z, R (e i) z ↔ F i z (prev (fun y => R (e y)) i) := by
  intro i z
  have agree : (fun y w => prev R (e i) (e y) w) = prev (fun y => R (e y)) i := by
    funext y w
    exact propext (and_congr_left' he.lt_iff_lt)
  rw [sol,← agree]
  constructor
  · rintro ⟨j,h,p⟩
    exact he.injective h ▸ p
  · exact fun p => ⟨i,rfl,p⟩

theorem one_recursion {X : Type} [LinearOrder X] (A : Accum O)
    {cast : N → O} {rank : O → X} (hc : StrictMono cast) (hr : StrictMono rank)
    (F : Address N O k → Z → (Address N O k → Z → Prop) → Prop)
    (R : Lex (Fin (k+1) → X) → Z → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ translate (A.stage cast rank) F j z (prev R j))) :
    ∃ H, ∀ i z, H i z ↔ F i z (prev H i) :=
  ⟨fun i => R (A.stage cast rank i),
    pullback (A.stage_order hc hr) F R (fun i z => sol _ z (A.stage_legal hr cast i))⟩

omit [LinearOrder N] in
/-- No external restriction to standard certificate sizes. The mesh of
addresses used for the histories may include other blocks as well. -/
theorem all_histories {C V S U : Type} {F : History.Rules I U V S}
    {D : History.Coding C I U V S} (s : History.Search F D)
    (minimal : (∃ j, ¬ s.present j) → ∃ j, ¬ s.present j ∧ ∀ i, i < j → s.present i)
    (cut : N → I) :
    ∀ n : N, ∃ c ∈ s.budget (cut n), D.last c = cut n ∧
      History.Pass F (fun j => j ≤ cut n) (D.read c) :=
  fun n => s.coverage minimal (cut n)

#print axioms Accum.stage_order
#print axioms one_recursion
#print axioms all_histories
end OmegaY.PTO.Gap.Uniform
