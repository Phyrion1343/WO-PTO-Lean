import TBMS.PTO.FormulaUpper
import TBMS.PTO.FormulaTarget
import TBMS.PTO.FormulaTransfer
import TBMS.PTO.FormulaCanonical
import TBMS.PTO.FormulaPack
import OneYTruth.ACA.TruthLower

/-! Lower bound over true arithmetic. Each layer uses the internally
definable embedding supplied by the preceding layer. In particular, the
indices need not form a standard initial segment. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Geo Second Calibration

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {P Q A : N → Prop} {ρ : Nat → N}

theorem raw_of_truth (m : ModelOf numberTruth W D) : ModelOf rawBase W D := by
  refine ⟨m.existsSet,?_⟩
  intro p a
  apply m.base
  cases a with
  | number h => exact .number (raw_correct _ h)
  | induction => exact .induction
  | comp a b => exact .comp a b

theorem restrict [Nonempty N] [LinearOrder N] [Zero N]
    (m : ModelOf numberTruth W D) (p : D P)
    (R : RawModel W) (eq : R.M.set = Definable W P)
    (n d : Nat) (h : Chain W (fun X => D X ∧ Definable W P X) ρ (d+1) Q)
    {e : N → N} (de : Fn R.M e)
    (le : ∀ i j, W (name n) i j → decode W Q (e i) (e j)) :
    TI R.M (W (name (n+d+1))) := by
  have lift {X : N → Prop} (u : Definable W P X) : Ad R.M X := by
    unfold Ad
    rwa [eq]
  have valid (i : Nat) : Local.Valid (Local.schedule (Tower.rel i)) Nat.succ entry
      (standard (name i)) (standard (name (i+1))) := by
    rw [named,named]
    exact Local.schedule_valid _
  induction d generalizing n Q e with
  | zero =>
    obtain ⟨L,l,E,a,b,t,_⟩ := h
    have laws := (Matrix.real_body (data R.toRaw L E Q) ρ).mp b
    obtain ⟨T⟩ := Local.target R (lift l.2) (lift a.2) laws de le
    obtain ⟨B,internal,cert⟩ := Local.transfer (m.transfer P) R _ _ _
      (Local.effective (Tower.pr n)) (valid n)
    apply Local.pullback T internal cert
    intro X x
    have dx : Definable W P X := eq ▸ x
    exact t X ⟨m.closed p dx,dx⟩
  | succ d ih =>
    obtain ⟨L,l,E,a,b,t,tail⟩ := h
    have laws := (Matrix.real_body (data R.toRaw L E Q) ρ).mp b
    obtain ⟨T⟩ := Local.target R (lift l.2) (lift a.2) laws de le
    obtain ⟨B,internal,cert⟩ := Local.transfer (m.transfer P) R _ _ _
      (Local.effective (Tower.pr n)) (valid n)
    obtain ⟨f,df,maps⟩ := Local.embedding T internal cert
    rw [show n + (d+1) + 1 = n+1 + d + 1 by omega]
    exact ih (n+1) tail df maps

theorem induction [Nonempty N] (m : ModelOf numberTruth W D) (n : Nat)
    (v : Valid W D (scheme n)) :
    Induct D (W (indexOf (stage n).index)) := by
  intro A ha
  let ρ := fun _ : Nat => Classical.arbitrary N
  obtain ⟨Q,q,start,h⟩ := (real_scheme n).mp (v ρ (fun _ => A) (fun _ => ha))
  obtain ⟨P,p,dA,_,chain⟩ := pack m q ha h
  obtain ⟨S,ord,z,s,pred⟩ := (raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with p)
  have id_le : ∀ i j, W (name 0) i j → decode W Q (id i) (id j) := by
    rw [start]
    exact fun _ _ a => a
  have ti := restrict m p R eq 0 n chain R.M.idFn id_le
  rw [Nat.zero_add] at ti
  exact ti A (by unfold Ad; rwa [eq])

theorem derivable (n : Nat) : Proven arithmeticTruth theory (stage n) := by
  apply complete
  intro N i W D non base hyp
  exact induction_valid (induction ⟨non,base⟩ n (hyp _ ⟨n,rfl⟩))

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.derivable

