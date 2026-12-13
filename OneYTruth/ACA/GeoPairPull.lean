import OneYTruth.ACA.GeoOrbit
import OneYTruth.ACA.PairFormula

/-! Transfer of transfinite induction along any internally represented
stage plan. The coding of labels is exactly that of the two set
variables of the pair sentence. -/
namespace OneY.PairPTO.ACA.Transfer
open PairClause Second.PairSyntax Geo

variable {N : Type} [Nonempty N] [LinearOrder N] [Zero N]
  {W : Nat → N → N → Prop} {P : N → Prop}

omit [LinearOrder N] [Zero N] in
private theorem decoded {L : N → Prop} (G : PairGraph W leftIndex rightIndex)
    (d : Definable W P L) : ∀ {f g}, DefFn W P f → DefFn W P g →
      Definable W P (fun i => decode W L (f i) (g i)) := by
  intro f g hf hg
  have e : (fun i => decode W L (f i) (g i)) = fun i => L (G.pair (f i) (g i)) := by
    funext i
    simp only [decode,← and_assoc,← G.graph]
    simp
  rw [e]
  exact d.subst (G.def_pair.comp hf hg)

theorem pair_from_plan
    (h : Transfer standard W P) (D : DefArithmetic W P) (less : W lessIndex = (· < ·))
    (G : PairGraph W leftIndex rightIndex) (u : N → N)
    (get : W fetchIndex = fun x y => u x = y) (r : Nat) {A : Plan N} {J : N → N → Prop}
    (internal : A.Internal D.model)
    (plan : A.Valid D.S (fun x y => u (G.pair x y)) J (fun k => W (layerIndex r) k k))
    {L E : N → Prop} (hl : Definable W P L) (he : Definable W P E)
    (valid : ∃ ρ, body.Real (language W r L E) (fun _ => False) ρ)
    (wo : Induct (Definable W P) (decode W L)) : Induct (Definable W P) J := by
  have df := Definable₂.rel W P fetchIndex
  rw [get] at df
  have app := h.append standard_less standard_left standard_right standard_fetch G get
  rw [less] at app
  let B : DefArithmetic W P := {D with
    atIndex := fun x y => u (G.pair x y)
    index_fn := G.def_app df
    append := app}
  let V := language W r L E
  let H : PairGraph V 3 4 := ⟨G.pair,G.left,G.right,G.fst,G.snd,G.inv,G.L,G.R⟩
  let R : Reading V := ⟨H,u,get⟩
  obtain ⟨ρ,t⟩ := valid
  have b := (R.real_body ρ).mp t
  have lt : V 2 = (· < ·) := less
  have ax := b.reflect
  simp only [Reading.ImpliesReflect,Reading.Inc,Reading.Low,Reading.Keep,Reading.End,lt] at ax
  let F : Label B.model := {
    L := decode W L
    layer := fun k => W (layerIndex r) k k
    R := R.R
    order_def := decoded G hl
    atom_def := fun df dg dh dj => decoded G he (G.def_pair.comp df dg) (G.def_pair.comp dh dj)
    trans := b.trans
    seed := b.seed
    weaken := b.weaken
    reflect := fun n c K θ β f hc inc low paid => ax n c K θ β f _ hc rfl inc low paid}
  have i : A.Internal B.model :=
    ⟨internal.width,fun x y => internal.pos x y,fun x y z c d => internal.edge x y z c d⟩
  exact i.pullback (W := F) plan wo

end OneY.PairPTO.ACA.Transfer

#print axioms OneY.PairPTO.ACA.Transfer.pair_from_plan
