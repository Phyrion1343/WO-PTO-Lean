import OneYTruth.OmegaPTO.FormulaTarget
import OneYTruth.OmegaPTO.FormulaTransfer
import OneYTruth.OmegaPTO.FormulaCanonical
import OneYTruth.OmegaPTO.Theory

/-! From the two-sorted closed sentence to formal induction along the
actual numerical fair order. The witness sets and an arbitrary induction
predicate are joined into a single parameter for the orbit construction.
Completeness gives a finite derivation over the auxiliary arithmetic
truth theory. The separate elimination theorem supplies cofinal
derivations over the recursive base. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Geo Second
open Fair.Code (presentation)

variable {N : Type} {W : Nat → N → N → Prop}
  {D : (N → Prop) → Prop} {L E : N → Prop}

theorem frame [LinearOrder N] [Zero N] (R : RawModel W) (K r : Nat)
    (hl : Ad R.M L) (he : Ad R.M E) : Local.Frame R.M (data R.toRaw K r L E) := by
  refine ⟨R.less,R.z,R.s,funext fun _ => funext fun _ => R.get _ _,?_,?_⟩
  · intro f g df dg
    apply (hl.subst (df.pair dg)).of_eq
    intro i
    rw [← R.p]
    exact (decode_eq R.toRaw L _ _).symm
  · intro f g h j df dg dh dj
    apply (he.subst ((df.pair dg).pair (dh.pair dj))).of_eq
    intro i
    rw [← R.p]
    exact (decode_eq R.toRaw E _ _).symm

theorem raw_of_truth (m : ModelOf numberTruth W D) : ModelOf rawBase W D := by
  refine ⟨m.existsSet,?_⟩
  intro p a
  apply m.base
  cases a with
  | number h => exact .number (raw_correct _ h)
  | induction => exact .induction
  | comp a b => exact .comp a b

theorem induction [Nonempty N] (m : ModelOf numberTruth W D) (K r : Nat)
    (v : Valid W D (scheme K r)) :
    Induct D (W (indexOf (presentation K r).index)) := by
  intro A ha
  let ρ := fun _ : Nat => Classical.arbitrary N
  obtain ⟨L,l,E,e,b,t⟩ := (real_reflection (fun _ => False) K (r+1)).mp
    (v ρ (fun _ => A) (fun _ => ha))
  obtain ⟨P,p,dL,dE,dA⟩ := join (m.transfer (fun _ => False)) m.base l e ha
  obtain ⟨S,ord,z,s,pred⟩ := (raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with p)
  let Q := data R.toRaw K (r+1) L E
  have a : Q.Laws := (Q.real_body ρ).mp b
  have w : TI R.M (decode W L) := fun _ h => t _ (m.closed p (eq ▸ h))
  have valid : Local.Valid (Local.stages K r) Nat.succ entry K (r+1)
      (standard (indexOf (presentation K r).index)) := by
    rw [standard_order]
    exact Local.canonical K r
  obtain ⟨B,internal,cert⟩ := Local.transfer (m.transfer P) R _ _ _ _
    (Local.effective K r) valid
  have lift {X : N → Prop} (d : Definable W P X) : Ad R.M X := by
    unfold Ad
    rwa [eq]
  have h : Local.Frame R.M Q := frame R K (r+1) (lift dL) (lift dE)
  exact h.induction a internal cert w A (lift dA)

theorem derivable (K : Nat) : DerivableOrders K := by
  intro r
  apply complete
  intro N i W D non base hyp
  exact induction_valid (induction ⟨non,base⟩ K r (hyp _ ⟨r,rfl⟩))

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.derivable
