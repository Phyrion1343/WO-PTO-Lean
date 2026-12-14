import OneYTruth.Gap.GOneCalcCore
import OneYTruth.Gap.GOneCalcChart

/-!
Transfer the numerical program for the pair order with the layer limit
as a free number variable, then apply the coded reflection witness.
-/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem plans (L : ℕ) (code : ∀ r x y, standard L (Nat.pair r x) y ↔
    (Calibration.pair r).lt x y) : Plans W L := by
  intro P h o z R r
  obtain ⟨a,wa,w,w',_⟩ := h.unary width_pr
  obtain ⟨b,po,p,p',_⟩ := h.unary position_pr
  obtain ⟨e,f⟩ := h.pr (r:=stageEdge) edge_pr
  have leq : W leftIndex = fun x y => R.left x = y := by
    rw [Second.Uniform.index_eq h (i:=leftIndex) (j:=fstIndex) (by
      rw [standard_left]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.fst_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm)
  have req : W rightIndex = fun x y => R.right x = y := by
    rw [Second.Uniform.index_eq h (i:=rightIndex) (j:=sndIndex) (by
      rw [standard_right]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.snd_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)
  let J := chart e L R.toRaw r w' p' leq req
  have tr := slice_truth h (spec a b e L) R.toRaw (PlanLanguage.body slots slot4 slot5 slot6)
    (PlanLanguage.pure _ _ _ _) (nat_valid e L w p f code) r
  have v := (PlanLanguage.real_body J slot4 ((at_less a b e L R.toRaw r).trans R.less)
    slot5 slot6 R.M.zero _).mp tr
  rw [show J.op 2 = R.M.S from R.s,show J.atPos = R.M.atIndex from funext fun i =>
    funext fun j => R.get _ _,at_order,at_layer] at v
  refine ⟨J.plan slot4,⟨?_,?_,?_⟩,v⟩
  · unfold J
    rw [chart_plan e L R.toRaw r w' p' leq req]
    have d : Fn R.M wa := R.M.graph (fun gu gv =>
      (R.relation a gu gv).of_eq (fun _ => by rw [w']))
    change Fn R.M (fun t => wa (R.pair r t))
    rw [R.p]
    exact d.comp (R.M.pair_fn (R.M.const r) R.M.ident)
  · unfold J
    rw [chart_plan e L R.toRaw r w' p' leq req]
    intro i j di dj
    have d : Fn R.M po := R.M.graph (fun gu gv =>
      (R.relation b gu gv).of_eq (fun _ => by rw [p']))
    change Fn R.M (fun t => po (R.pair r (R.pair (i t) (j t))))
    rw [R.p]
    exact d.comp (R.M.pair_fn (R.M.const r) (di.pair dj))
  · unfold J
    rw [chart_plan e L R.toRaw r w' p' leq req]
    intro i j k x y di dj dk dx dy
    change Ad R.M (fun t => slice (spec a b e L) R.toRaw r slot4 (i t)
      (R.pair (j t) (R.pair (k t) (R.pair (x t) (y t)))))
    rw [at_edge,R.p]
    exact R.relation e (R.M.pair_fn (R.M.const r) di) (dj.pair (dk.pair (dx.pair dy)))

open Second

theorem block_induction (m : ModelOf numberTruth W D) (v : Valid W D statement)
    (S : Raw W) (L : ℕ)
    (code : ∀ r x y, standard L (Nat.pair r x) y ↔ (Calibration.pair r).lt x y)
    (r : N) : Induct D (fun x y => W L (S.pair r x) y) :=
  read_blocks m v S L (plans L code) r

#print axioms block_induction
end OmegaY.PTO.Gap.GOneCalc
