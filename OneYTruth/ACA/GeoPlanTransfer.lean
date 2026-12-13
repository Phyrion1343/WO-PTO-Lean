import OneYTruth.ACA.GeoPlanReading
import OneYTruth.ACA.GeoArithmetic

/-! Transfer of all numerical facts needed by the sparse embedding.
No assumption is placed on the order of the chosen reflection witness. -/
namespace OneY.PairPTO.ACA.Transfer
open PairClause PlanLanguage Geo Sparse.Least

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

private noncomputable def opNames (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => fetchIndex

private def ops {N : Type} (a b c d : N → N) : Nat → N → N
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def chart {N : Type} {W : Nat → N → N → Prop} (G : PairGraph W leftIndex rightIndex)
    {a b c : Nat} {wa po su u : N → N} (w : W a = fun x y => wa x = y)
    (p : W b = fun x y => po x = y) (t : W c = fun x y => su x = y)
    (g : W fetchIndex = fun x y => u x = y) : Chart W (opNames a b c) where
  G := G
  op := ops wa po su u
  graph i := by
    match i with
    | 0 => exact w
    | 1 => exact p
    | 2 => exact t
    | _ + 3 => exact g

private theorem nat_plan (A : Plan Nat) {a b c e : Nat}
    (w : standard a = fun x y => A.width x = y)
    (p : standard b = fun x y => onPair A x = y)
    (t : standard c = fun x y => Nat.succ x = y) (f : standard e = stageEdge A) :
    (chart (PairGraph.nat standard_left standard_right) w p t standard_fetch).plan e = A := by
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

theorem plan (h : Transfer standard W P) (D : DefArithmetic W P)
    (less : W lessIndex = (· < ·)) (G : PairGraph W leftIndex rightIndex)
    (u : N → N) (get : W fetchIndex = fun x y => u x = y)
    (n : Nat) (A : Plan Nat) (eff : A.Effective)
    (val : A.Valid Nat.succ entry (Sparse.Code.lt (n+1)) (fun x => x < n+1)) :
    ∃ B : Plan N, B.Internal D.model ∧ B.Valid D.S (fun x y => u (G.pair x y))
      (W (indexOf (Calibration.pair n).index)) (fun x => W (layerIndex (n+1)) x x) := by
  obtain ⟨a,wa,w,w',dw⟩ := h.unary eff.width
  obtain ⟨b,po,p,p',dp⟩ := h.unary (pos_pr eff)
  obtain ⟨c,su,t,t',_⟩ := h.unary Primrec.succ
  obtain ⟨e,f⟩ := h.pr (r := stageEdge A) (stage_pr eff)
  have sc := h.successor standard_less t t'
  rw [less] at sc
  have ss : su = D.S := by
    funext i
    have law (j : N) : su i ≤ j ↔ D.S i ≤ j :=
      not_lt.symm.trans ((sc i j).trans (D.next i j).symm)
    exact le_antisymm ((law _).mpr le_rfl) ((law _).mp le_rfl)
  subst su
  let L := indexOf (Calibration.pair n).index
  let K := layerIndex (n+1)
  let I := chart (PairGraph.nat standard_left standard_right) w p t standard_fetch
  let J := chart G w' p' t' get
  have tr := h.truth (PlanLanguage.body (opNames a b c) e L K) (PlanLanguage.pure _ _ _ _) (by
    intro ρ
    rw [PlanLanguage.real_body I e standard_less L K Nat.zero_le ρ]
    have lt : standard L = Sparse.Code.lt (n+1) := by
      unfold L
      rw [standard_index, program_eq]
      rfl
    have code : I.atPos = entry := by
      funext i j
      exact fetch_pair i j
    have y : I.plan e = A := nat_plan A w p t f
    rw [y, lt, code, show standard K = _ from standard_layer (n+1)]
    exact val) (fun _ => 0)
  refine ⟨J.plan e, ?_, (PlanLanguage.real_body J e less L K D.zero _).mp tr⟩
  refine ⟨dw,?_,?_⟩
  · intro i j di dj
    exact dp.comp (G.def_pair.comp di dj)
  · intro i j k x y di dj dk dx dy
    have pair := G.def_pair (P := P)
    exact (Definable₂.rel W P e).pre di (pair.comp dj (pair.comp dk (pair.comp dx dy)))

end OneY.PairPTO.ACA.Transfer
#print axioms OneY.PairPTO.ACA.Transfer.plan
