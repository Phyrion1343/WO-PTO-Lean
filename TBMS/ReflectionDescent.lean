import TBMS.Reflection
import TBMS.Native

/-! Semantic descent for changes of finite row partitions. The relation on
band matrices has only geometric inputs. The final transfer theorem displays
the simulation obligation for the original TBMS program explicitly. -/

namespace TBMS

open OneYTruth.InitialStage OneYTruth.RootSemantics YesMetaZFC.BMS
open scoped Ordinal

universe u

/-- The finite band matrix for a nonempty physical expression. -/
structure BandMatrix (Θ : Ordinal.{u}) where
  matrix : ValidArray
  nonempty : 0 < matrix.raw.length
  count : Nat
  endpoint : Fin count → Set.Iic Θ
  increasing : StrictMono endpoint
  supported : ∀ {j i k}, isAncestor matrix.raw j i k = true → j < count
  lastHeight : Set.Iic Θ

def BandMatrix.last {Θ : Ordinal.{u}} (A : BandMatrix Θ) : Fin A.matrix.raw.length :=
  ⟨A.matrix.raw.length-1, by have := A.nonempty; omega⟩

/-- A target ancestor is justified by a source ancestor between the embedded
columns, in a band whose upper endpoint is at least the target upper endpoint. -/
structure EdgeTransport {Θ : Ordinal.{u}} {m : Nat} (source : ValidArray)
    (sourceEnd : Fin m → Set.Iic Θ) (target : BandMatrix Θ) where
  col : Fin target.matrix.raw.length → Fin source.raw.length
  increasing : StrictMono col
  edges : ∀ (row : Nat) (i k : Fin target.matrix.raw.length)
    (h : isAncestor target.matrix.raw row i.val k.val = true),
    ∃ q : Fin m, target.endpoint ⟨row,target.supported h⟩ ≤ sourceEnd q ∧
      isAncestor source.raw q.val (col i).val (col k).val = true

/-- The three nonempty-child cases of labelled band descent. -/
inductive BandTransition {Θ : Ordinal.{u}} (B A : BandMatrix Θ) : Prop where
  | trim (t : EdgeTransport A.matrix A.endpoint B) (left : t.col B.last < A.last)
  | refine (t : EdgeTransport A.matrix A.endpoint B) (same : t.col B.last = A.last)
      (shorter : B.lastHeight < A.lastHeight)
  | copy (c : ExpansionContext A.matrix) (n : Nat)
      (t : EdgeTransport (A.matrix.expand n) A.endpoint B)

namespace BandMatrix

variable {Θ : Ordinal.{u}} (e : Set.Iic Θ → Index.{u})

def roots (A : BandMatrix Θ) (j : Fin A.count) : Ordinal.{u} := (e (A.endpoint j)).val

def reserve : Index.{u} := e ⟨Θ, show Θ ≤ Θ from le_rfl⟩

abbrev Rep (A : BandMatrix Θ) := StabilityFrame.StableRepresentation
  (bandFrame (A.roots e) (reserve e).val) A.matrix

def weight (A : BandMatrix Θ) (f : A.Rep e) : Ordinal.{u} × Ordinal.{u} :=
  ((f.label A.last).val,A.lastHeight.val)

private theorem roots_mono (he : StrictMono e) (A : BandMatrix Θ) : StrictMono (A.roots e) :=
  fun _ _ h => he (A.increasing h)

private theorem roots_below (he : StrictMono e) (A : BandMatrix Θ) (j : Fin A.count) :
    A.roots e j ≤ (reserve e).val :=
  he.monotone (show A.endpoint j ≤ (⟨Θ,show Θ ≤ Θ from le_rfl⟩ : Set.Iic Θ) from
    (A.endpoint j).property)

private def transfer (he : StrictMono e) {m : Nat} {source : ValidArray}
    {ends : Fin m → Set.Iic Θ} {B : BandMatrix Θ} (t : EdgeTransport source ends B)
    (f : StabilityFrame.StableRepresentation
      (bandFrame (fun i => (e (ends i)).val) (reserve e).val) source) : B.Rep e :=
  transportBandRepresentation f t.col t.increasing (by
    intro row i k h
    obtain ⟨q, hq, ha⟩ := t.edges row i k h
    exact ⟨B.supported h,q,he.monotone hq,ha⟩)

private theorem weight_descends (he : StrictMono e) (hAdeq : ∀ i, Adequate (e i).val)
    {A B : BandMatrix Θ} (step : BandTransition B A) (f : A.Rep e) :
    ∃ g : B.Rep e, Prod.Lex (· < ·) (· < ·) (B.weight e g) (A.weight e f) := by
  cases step with
  | trim t left =>
    exact ⟨transfer e he t f, Prod.Lex.left _ _ (f.strictlyIncreasing left)⟩
  | refine t same shorter =>
    refine ⟨transfer e he t f, Prod.lex_def.mpr (Or.inr ⟨?_,shorter⟩)⟩
    exact congrArg (fun i => (f.label i).val) same
  | copy c n t =>
    obtain ⟨f',bound⟩ := bandCopy_below_badRoot (A.roots e) (reserve e).val
      (hAdeq _) (fun j => hAdeq (A.endpoint j)) (roots_below e he A) (roots_mono e he A) c n f
    have hParent : c.parentColumn < A.last.val := by
      have ha := c.array_length
      have h := c.parentColumn_lt_lastIndex
      simp only [last]
      omega
    refine ⟨transfer e he t f', Prod.Lex.left _ _ ?_⟩
    exact lt_trans (bound (t.col B.last))
      (f.strictlyIncreasing (show (⟨c.parentColumn,_⟩ : Fin A.matrix.raw.length) < A.last from hParent))

end BandMatrix

/-- There is no infinite trajectory of these certified geometric changes,
even if a different partition is selected at every step. -/
theorem bandTransition_wellFounded (Θ : Ordinal.{u}) (hΘ : Θ < ω₁) :
    WellFounded (BandTransition (Θ := Θ)) := by
  obtain ⟨e,he,hSupply⟩ := exists_rowEndpoints Θ hΘ
  let rel : (Ordinal.{u} × Ordinal.{u}) → (Ordinal.{u} × Ordinal.{u}) → Prop :=
    Prod.Lex (· < ·) (· < ·)
  have wf : WellFounded rel := Ordinal.lt_wf.prod_lex Ordinal.lt_wf
  have inductionAt (w : Ordinal.{u} × Ordinal.{u}) :
      ∀ (A : BandMatrix Θ) (f : A.Rep e), A.weight e f = w → Acc BandTransition A := by
    induction w using wf.induction with
    | h w ih =>
      intro A f eq
      constructor
      intro B step
      obtain ⟨g,hg⟩ := BandMatrix.weight_descends e he (fun i => (hSupply i).2) step f
      exact ih (B.weight e g) (eq ▸ hg) B g rfl
  constructor
  intro A
  obtain ⟨f⟩ := bandInitialRepresentation (A.roots e) (BandMatrix.reserve e)
    (BandMatrix.roots_below e he A) A.matrix A.supported
  exact inductionAt _ A f rfl

/-- To use semantic descent on an actual expression, its geometry must cover
*each successful native step*, with an explicit certificate for the child.
The distinguished empty expression is the only separate terminal case. -/
theorem nativeAcc_of_bandSimulation {Θ : Ordinal.{u}} (hΘ : Θ < ω₁)
    (represents : Native.Expr → BandMatrix Θ → Prop)
    (follows : ∀ x A, represents x A → x ≠ .nil →
      ∀ n y, Native.fs x n = some y → y = .nil ∨ ∃ B, represents y B ∧ BandTransition B A)
    {x : Native.Expr} {A : BandMatrix Θ} (hx : represents x A) :
    Acc Native.Step (.finite x) := by
  induction A using (bandTransition_wellFounded Θ hΘ).induction generalizing x with
  | h A ih =>
    constructor
    intro c hc
    cases hc with
    | finite _ y n hne hy =>
      rcases follows x A hx hne n y hy with rfl | ⟨B,hB,step⟩
      · exact Native.acc_zeros 0
      · exact ih B step hB

end TBMS

