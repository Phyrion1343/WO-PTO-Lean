import OneYTruth.ACA.GeoPairNames
import OneYTruth.ACA.GeoBridge
import OneYTruth.ACA.Raw

/-!
# A uniform presentation of all symbols occurring in the schemes

Projection programs are literal. The remaining fixed and varying symbols
use a finite list of programs chosen once. All varying indices are obtained
by the primitive recursive operation of specializing a program.
-/
namespace OneY.PairPTO.ACA
open Nat.Partrec (Code)
open Geo Codes Scripts Encodable Denumerable

def uniformLeft := Raw.fstIndex
def uniformRight := Raw.sndIndex

theorem standard_uniformLeft : standard uniformLeft = fun x y => x.unpair.1 = y :=
  funext fun x => funext fun y => propext ((Raw.standardModel.fst_graph x y).trans eq_comm)

theorem standard_uniformRight : standard uniformRight = fun x y => x.unpair.2 = y :=
  funext fun x => funext fun y => propext ((Raw.standardModel.snd_graph x y).trans eq_comm)

noncomputable def uniformFetch := PairClause.fetchIndex

theorem standard_uniformFetch : standard uniformFetch = fun x y => Transfer.fetch x = y :=
  PairClause.standard_fetch

private theorem uniformity (A : Nat → Nat → Nat → Prop)
    (h : REPred (fun z : Nat × Nat × Nat => A z.1 z.2.1 z.2.2)) :
    ∃ f : Nat → Nat, Primrec f ∧ ∀ n, standard (f n) = A n := by
  let decode3 := fun z : Nat => (z.unpair.1,z.unpair.2.unpair)
  have pr : Primrec decode3 := (Primrec.fst.comp Primrec.unpair).pair
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  unfold REPred at h
  have p := (h.comp pr.to_comp).map (Computable.const (1 : Nat)).to₂
  obtain ⟨c,e⟩ := Code.exists_code.mp (Partrec.nat_iff.mp p)
  refine ⟨fun n => indexOf (c.curry n),
    indexOf_pr.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id),fun n => ?_⟩
  funext x y
  apply propext
  rw [Raw.standard_test_code,Code.eval_curry,e]
  simp [Part.mem_map_iff,Part.mem_assert_iff,decode3]

private theorem layers :
    ∃ f : Nat → Nat, Primrec f ∧ ∀ n, standard (f n) = fun x _ => x < n :=
  uniformity (fun n x _ => x < n)
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).computablePred.to_re

noncomputable def uniformLayer : Nat → Nat := layers.choose

theorem uniformLayer_pr : Primrec uniformLayer := layers.choose_spec.1
theorem standard_uniformLayer (n : Nat) :
    standard (uniformLayer n) = fun x _ => x < n := layers.choose_spec.2 n

private theorem starts : ∃ f : Nat → Nat, Primrec f ∧
    ∀ n, standard (f n) = fun x y => (machine n).start x = y := by
  have init : Primrec (fun z : Nat × Nat × Nat => initial z.1 z.2.1) :=
    primrec_pack (D := fun _ => Scores.initial) Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  apply uniformity
  exact (Primrec.eq.comp (Primrec.encode.comp init)
    (Primrec.snd.comp Primrec.snd)).computablePred.to_re

noncomputable def uniformStart : Nat → Nat := starts.choose

theorem uniformStart_pr : Primrec uniformStart := starts.choose_spec.1
theorem standard_uniformStart (n : Nat) :
    standard (uniformStart n) = fun x y => (machine n).start x = y := starts.choose_spec.2 n

private theorem rounds : ∃ f : Nat → Nat, Primrec f ∧
    ∀ n, standard (f n) = (machine n).step := by
  apply uniformity
  let Z := Nat × Nat × Nat
  let test := fun z : Z => fun i : Nat => witness z.1 z.2.1 z.2.2 i
  have check : PrimrecPred (fun z : Z × Nat => test z.1 z.2) := by
    have x : Primrec (fun z : Z × Nat => decode (α := Box) z.1.2.1) :=
      Primrec.decode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have y : Primrec (fun z : Z × Nat => decode (α := Box) z.1.2.2) :=
      Primrec.decode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.eq.comp (Primrec.option_isSome.comp y) (Primrec.const true)).and
      (Primrec.eq.comp (primrec_finishB (Primrec.fst.comp Primrec.fst) Primrec.snd x) y)
  classical
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (test z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  rcases z with ⟨s,x,y⟩
  change _ ↔ Codes.step s x y
  rw [step_arith]
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    have b : witness s x y i := of_decide_eq_true (Part.mem_some_iff.mp hi).symm
    exact ⟨i,ofNat Box x,ofNat Box y,encode_ofNat _,encode_ofNat _,b⟩
  · rintro ⟨i,_,_,_,_,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

noncomputable def uniformRound : Nat → Nat := rounds.choose

theorem uniformRound_pr : Primrec uniformRound := rounds.choose_spec.1
theorem standard_uniformRound (n : Nat) :
    standard (uniformRound n) = (machine n).step := rounds.choose_spec.2 n

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.uniformLayer_pr
#print axioms OneY.PairPTO.ACA.uniformStart_pr
#print axioms OneY.PairPTO.ACA.uniformRound_pr
#print axioms OneY.PairPTO.ACA.standard_uniformRound

