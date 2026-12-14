import OneYTruth.Gap.CompOrd
import OneYTruth.Gap.CompLaws
import OneYTruth.Gap.CompArith
import OneYTruth.Gap.CompNat
import OneYTruth.Gap.CompTarget
import OneYTruth.Gap.CompRecursion
import OneYTruth.Gap.AuxTransfer

/-! Compilation of the entire finite auxiliary calculus (§§3–6).
The initial point supplies an ordinal name by one allocation. There is
no initial predicate table, external oracle or assumption on the order
presented to the resulting challenge machine. -/
namespace OmegaY.PTO.Gap
open Aux OmegaY.PTO.Gap.Comp OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
namespace Comp.Setup

def initial (T : Setup K r m D X) (x : ℕ) : T.State where
  b := T.W.E
  points := {T.W.p,T.A.sep}
  ord := ∅
  slot := fun _ _ => T.W.p
  tickets := {x}
  middle := by simp
  below := by
    intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact T.W.lt
    · exact T.A.small.trans T.W.lt
  first := by simp
  inside := by simp
  active := by simp
  high := by simp
  across := by simp

theorem initial_pay (T : Setup K r m D X) (x n : ℕ) :
    T.Pay (T.initial x) (T.ordBudget n) := by
  have a : (T.initial x).Site T.W.p :=
    ⟨⟨T.A.small,by simp [initial]⟩,by simp [initial]⟩
  exact ⟨_,a,T.W.start (Nat.lt_succ_self (r+4)) (T.fixed_fit _ _ T.A.small)⟩

variable [WellFoundedLT X]

theorem supplies (T : Setup K r m D X) (p : F K r m) (h : p ∈ theory T.sig) :
    T.data.supplies p := by
  change Aux.Axiom T.sig p at h
  cases h with
  | law h => exact laws T.numeric T.lawOps h
  | arithmetic h => exact T.numeric.arithmetic h
  | natInd => exact Numeric.natInd (N:=T.numeric)
  | comprehension i j p h => exact T.comprehension i j p h
  | ordInd i j p ne free => exact T.ordInd i j p ne free
  | bounded n i j p ne free => exact T.bounded n i j p ne free
  | recurs i => exact T.recursion i

theorem start (T : Setup K r m D X) (Q : Presentation) (eq : T.P = Q.lt)
    (d : Refute (theory T.sig) (Aux.target Q)) (x : ℕ) : Answer Q.lt T.W.E {x} := by
  have c := Data.tableau T.rules T.supplies d
  have b := T.comprehension 0 1 (F.atom (.mem 0 0)).neg (by
    simp [F.neg,F.bot,F.free,Atom.used])
  let N : Numeric T.data Q.lt := eq ▸ T.numeric
  obtain ⟨n,a⟩ := Numeric.target N b c
  obtain ⟨u,f,z,step,_,_⟩ := spawn_static (T.initial_pay x (n+1))
    (T.fixed_lt (r+4) (Nat.lt_succ_self n)) 0
  let v : Store K r m X := ⟨fun _ => 0,fun _ => .outside,fun _ => z⟩
  have ok : Ready u u.b v := by
    intro s i
    cases s with
    | num | set => trivial
    | ord => exact name step.new
  have tk : N.ticket u x := by
    have h : T.numeric.ticket u x := by
      change x ∈ u.tickets
      rw [← step.eq]
      exact Set.mem_singleton _
    have transfer (P : ℕ → ℕ → Prop) (e : T.P = P) :
        (show Numeric T.data P from e ▸ T.numeric).ticket u x := by
      cases e
      exact h
    exact transfer _ eq
  rw [← eq]
  exact step.raise (a _ v x step.pay ok tk)

end Comp.Setup

theorem Aux.compiles (S : Signature K r m) : Compiles S := by
  intro Q d
  refine ⟨r+4,?_⟩
  intro X order wf W strong
  obtain ⟨A⟩ := Anchors.frame W 0
  let D := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let T : Setup K r m D X := ⟨W,strong,A,S,depth,le_max_left _ _,Q.lt⟩
  exact ⟨_,⟨machine Q.lt W.E (T.start Q rfl d)⟩⟩

#print axioms Aux.compiles
end OmegaY.PTO.Gap
