import OneYTruth.Gap.LateQuery
import OneYTruth.Gap.NameLateGeneration

/-!
# From a readable comparison table to the original model with placement

The late comprehension proof precedes the construction of the head.
Only afterwards do we use the resulting full Tarski relations on
nonstandard codes to supply the history certificates. This order
avoids presupposing that the name quotient satisfies the head axioms.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open OneY.PairPTO.ACA.Second Reduct Formula Function NameCode
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)} {i j : Index H k}
    {n m : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {φ : Formula}
    {σ : ℕ → S.level i} {τ : ℕ → Num V}
open BoundedDef HullTriangle
variable {X : Type} {Γ : Set (X → U)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem present (stage : S.stage = Prod.fst) (mem : Mem P = S.mem)
    (child : ∀ i x t, S.child t (baseDigit H k i,x) ↔
      ∃ j, j < i ∧ t.1 = baseDigit H k j ∧ Mem (part V) (EarlyOut H j t.2) (EarlyOut H i x))
    (d : NameRead S C)
    (rows : ∀ i, Late H i → ∃ R, Realizes S i R ∧ SatRead H i R ∧
      ∀ a s, S.child s (i,a) ↔ LateChild H i R a s)
    (vl : Constructible Truth.checks (part V))
    (ac : Graph.Choice (part V)) (hc : Graph.HC (part V))
    (no : ¬∃ f, Graph.Surj V f H.omega H.height) (L : RankTransfer.Placement H W D) :
    ∃ (Q : ℕ → S.Obj → S.Obj → Prop) (A : Thin.Model true k Q),
      Nonempty (RankTransfer.Placement A.toHeadData W D) := by
  have r : EarlyRead S C := d.early
  have T : EarlyTable H k S :=
    ⟨stage,child,fun i j x y => EarlyRead.eq r i j x y⟩
  have late : LateDef S := by
    apply late_define stage
    intro i m
    obtain ⟨a,u,_,p⟩ := rows i m
    exact ⟨a,u,p⟩
  refine T.present vl r mem (d.minima stage mem) late (d.query stage) ?_ ac hc no L
  intro Q b M F _ i m
  obtain ⟨a,u,v,p⟩ := rows i m
  exact certificate F stage d v u p

#print axioms present
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
