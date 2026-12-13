import OneYTruth.OmegaPTO.FormulaRealized
import OneYTruth.OmegaPTO.FairExact
import OneYTruth.OmegaPTO.FairPRKeys

/-! The fair stage can use a pairing convention different from the one
in the formal language. Translate a key by evaluating its K coordinates
with the *actual* lookup program of the arithmetic signature. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Keys
open scoped Fair.Code
open Nat.Partrec (Code)

def HeldPR (K r : Nat) : Prop :=
  ∀ {A : Type} [Primcodable A] {m i : A → Nat} {q : A → Key K Nat} {x y : A → Nat},
    Primrec m → Primrec i → Primrec q → Primrec x → Primrec y →
    PrimrecPred (fun a => (Fair.atTime K r (m a)).Held (i a) (q a) (x a) (y a))

private def tail (n : Nat) := n.unpair.2
private def tailsCode : Code := .prec .id (.comp .right (.comp .right .right))

private theorem run_tails (x i : Nat) :
    Raw.standardModel.run tailsCode (Nat.pair x i) (tail^[i] x) := by
  let R := Raw.standardModel
  induction i with
  | zero =>
    apply (R.prec_zero _ _ _ _).mpr
    change x ∈ Code.id.eval x
    rw [Code.eval_id]
    exact Part.mem_some _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply (R.prec_succ _ _ _ _ _).mpr
    refine ⟨_,ih,(R.comp_eq _ _ _ _).mpr ⟨_,?_,(R.right_eq _ _).mpr rfl⟩⟩
    exact (R.comp_eq _ _ _ _).mpr
      ⟨_,(R.right_eq _ _).mpr (R.right_pair _ _).symm,(R.right_eq _ _).mpr (R.right_pair _ _).symm⟩

theorem entry_pr : Primrec₂ entry := by
  have formula (x i : Nat) : (tail^[i] x).unpair.1 = entry x i := by
    let R := Raw.standardModel
    apply (R.lookup_graph _ _).mp
    apply (R.graph _ _ _).mpr
    exact (R.comp_eq _ _ _ _).mpr ⟨_,run_tails x i,(R.left_eq _ _).mpr rfl⟩
  have it : Primrec (fun z : Nat × Nat => tail^[z.2] z.1) :=
    Primrec.nat_iterate Primrec.snd Primrec.fst
      (Primrec₂.mk (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  exact Primrec₂.mk ((Primrec.fst.comp (Primrec.unpair.comp it)).of_eq fun z => formula z.1 z.2)

def numericKey (K p : Nat) : Key K Nat := toLex fun i => Fair.coord (entry p i.val)

theorem numericKey_pr (K) : Primrec (numericKey K) := by
  apply Fair.Code.make
  intro i
  exact Fair.Code.primrec_coord.comp (entry_pr.comp Primrec.id (Primrec.const i.val))

theorem numericKey_eq (K p : Nat) :
    mapKey (Equiv.refl Nat) (key (Equiv.refl Nat) K p) = numericKey K p := by
  funext i
  cases e : entry p i.val <;> simp [mapKey,key,numericKey,e,coord,Fair.coord]

def SeenAtom (K r : Nat) (z : Nat × Nat) (m : Nat) : Prop :=
  (Fair.atTime K r m).Held z.1.unpair.1 (numericKey K z.1.unpair.2) z.2.unpair.1 z.2.unpair.2

variable {K r : Nat}

open scoped Classical in
theorem atoms_re (p : HeldPR K r) : REPred (fun z => ∃ m, SeenAtom K r z m) := by
  have a : Primrec (fun z : (Nat × Nat) × Nat => z.1.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)
  have b : Primrec (fun z : (Nat × Nat) × Nat => z.1.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
  have check : PrimrecPred (fun z : (Nat × Nat) × Nat => SeenAtom K r z.1 z.2) :=
    p Primrec.snd (Primrec.fst.comp a) ((numericKey_pr K).comp (Primrec.snd.comp a))
      (Primrec.fst.comp b) (Primrec.snd.comp b)
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (SeenAtom K r z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

theorem fair_presented {A : Presentation} (o : A.lt = Fair.Lt K r)
    (p : HeldPR K r) : Presented K (r+1) A := by
  let O := IsWellOrder.linearOrder (Fair.Lt K r)
  let d : @Fair.Naming K r Nat O := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  refine ⟨Nat,O,Equiv.refl _,d.witness,?_,?_⟩
  · rw [o]
    exact fun _ _ => Iff.rfl
  · refine (atoms_re p).of_eq fun z => ?_
    rw [atomSet,Nat.unpair_pair]
    change _ ↔ ∃ m, (Fair.atTime K r m).Held z.1.unpair.1
      (mapKey (Equiv.refl Nat) (key (Equiv.refl Nat) K z.1.unpair.2)) z.2.unpair.1 z.2.unpair.2
    rw [numericKey_eq]
    rfl

theorem fair_realized {C : Nat → Presentation} (o : ∀ r, (C r).lt = Fair.Lt K r)
    (p : ∀ r, HeldPR K r) : Realized (scheme K) C :=
  realized (fun r => fair_presented (o r) (p r))

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.fair_presented
#print axioms OmegaY.PTO.Sentence.fair_realized
