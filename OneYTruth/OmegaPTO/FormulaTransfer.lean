import OneYTruth.OmegaPTO.FormulaReadingPlan
import OneYTruth.OmegaPTO.FormulaCode
import OneYTruth.ACA.RawInstance
import OneYTruth.ACA.UniformProof

/-! True arithmetic is used only to transfer a *finite first-order*
assertion about the numerical stage program, including its local
transition certificate. The order and edge sets quantified in the
reflection axiom remain arbitrary. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw

private def onPair (A : Plan Nat) (z : Nat) := A.pos z.unpair.1 z.unpair.2
private def stageEdge (A : Plan Nat) (t z : Nat) :=
  A.edge t z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2.unpair.1 z.unpair.2.unpair.2.unpair.2

private theorem pos_pr {A : Plan Nat} (eff : A.Effective) : Primrec (onPair A) :=
  eff.pos.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

private theorem stage_pr {A : Plan Nat} (eff : A.Effective) : PrimrecRel (stageEdge A) := by
  have d := Primrec.unpair.comp (Primrec.snd (α := Nat) (β := Nat))
  have e := Primrec.unpair.comp (Primrec.snd.comp d)
  have f := Primrec.unpair.comp (Primrec.snd.comp e)
  exact eff.edge.comp (Primrec.fst.pair ((Primrec.fst.comp d).pair ((Primrec.fst.comp e).pair f)))

private def opNames (a b K r : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => succIndex
  | 3 => lookupIndex
  | 4 => runIndex (.const K)
  | 5 => runIndex (.const r)
  | _ => zeroIndex

private def ops {N : Type} (a b c d : N → N) (K r z : N) : Nat → N → N
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => fun _ => K
  | 5 => fun _ => r
  | _ => fun _ => z

private def chart {N : Type} {W : Nat → N → N → Prop} (G : PairGraph W leftIndex rightIndex)
    (R : Raw W) {a b : Nat} (K r : Nat) {wa po : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y) : Chart W (opNames a b K r) where
  G := G
  op := ops wa po R.S R.lookup (num R K) (num R r) R.zero
  graph i := by
    match i with
    | 0 => exact w
    | 1 => exact p
    | 2 => exact funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
    | 3 => exact funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
    | 4 => exact graph_const R K
    | 5 => exact graph_const R r
    | _ + 6 => exact funext fun x => funext fun y => propext ((R.zero_graph x y).trans eq_comm)

private theorem nat_plan (A : Plan Nat) {a b e : Nat} (K r : Nat)
    (w : standard a = fun x y => A.width x = y)
    (p : standard b = fun x y => onPair A x = y) (f : standard e = stageEdge A) :
    (chart (PairGraph.nat standard_left standard_right) standardModel K r w p).plan e = A := by
  have po : (fun i j => onPair A (Nat.pair i j)) = A.pos := by
    funext i j
    simp [onPair]
  have edge : (fun i k r x y => standard e i (Nat.pair k (Nat.pair r (Nat.pair x y)))) = A.edge := by
    funext i k r x y
    simp [f,stageEdge]
  change (⟨A.width,fun i j => onPair A (Nat.pair i j),
    fun i k r x y => standard e i (Nat.pair k (Nat.pair r (Nat.pair x y)))⟩ : Plan Nat) = _
  rw [po,edge]

variable {N : Type} [Nonempty N] [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    {P : N → Prop}

private def projection (h : Transfer standard W P) (R : Raw W) : PairGraph W leftIndex rightIndex where
  pair := R.pair
  left := R.left
  right := R.right
  fst := R.left_pair
  snd := R.right_pair
  inv := R.pair_unpair
  L := by
    rw [Second.Uniform.index_eq h (i:=leftIndex) (j:=fstIndex) (by
      rw [standard_left]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.fst_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm)
  R := by
    rw [Second.Uniform.index_eq h (i:=rightIndex) (j:=sndIndex) (by
      rw [standard_right]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.snd_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)

theorem transfer (h : Transfer standard W P) (R : RawModel W)
    (K r L : Nat) (A : Plan Nat) (eff : A.Effective)
    (val : Valid A Nat.succ entry K r (standard L)) :
    ∃ B : Plan N, B.Internal R.M ∧
      Valid B R.M.S R.M.atIndex (num R.toRaw K) (num R.toRaw r) (W L) := by
  obtain ⟨a,wa,w,w',_⟩ := h.unary eff.width
  obtain ⟨b,po,p,p',_⟩ := h.unary (pos_pr eff)
  obtain ⟨e,f⟩ := h.pr (r := stageEdge A) (stage_pr eff)
  let I := chart (PairGraph.nat standard_left standard_right) standardModel K r w p
  let J := chart (projection h R.toRaw) R.toRaw K r w' p'
  have tr := h.truth (Syntax.laws (opNames a b K r) e L) (Syntax.pure_laws _ _ _) (by
    intro ρ
    rw [Syntax.real_laws I standard_less (fun _ => rfl) (fun _ => num_nat K)
      (fun _ => num_nat r) e L Nat.zero_le ρ]
    rw [show I.plan e = A from nat_plan A K r w p f]
    exact val) (fun _ => 0)
  have v := (Syntax.real_laws J R.less (fun _ => R.z)
    (K:=num R.toRaw K) (r:=num R.toRaw r) (fun _ => rfl) (fun _ => rfl) e L R.M.zero _).mp tr
  rw [show J.op 2 = R.M.S from R.s,show J.atPos = R.M.atIndex from funext fun i =>
    funext fun j => R.get _ _] at v
  refine ⟨J.plan e,⟨?_,?_,?_⟩,v⟩
  · apply R.M.graph
    intro u v hu hv
    exact (R.relation a hu hv).of_eq (fun i => by rw [w']; rfl)
  · intro i j di dj
    have d : Fn R.M po := R.M.graph (fun gu gv =>
      (R.relation b gu gv).of_eq (fun _ => by rw [p']))
    change Fn R.M (fun t => po (R.pair (i t) (j t)))
    rw [R.p]
    exact d.comp (di.pair dj)
  · intro i j k x y di dj dk dx dy
    change Ad R.M (fun t => W e (i t) (R.pair (j t) (R.pair (k t) (R.pair (x t) (y t)))))
    rw [R.p]
    exact R.relation e di (dj.pair (dk.pair (dx.pair dy)))

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.transfer
