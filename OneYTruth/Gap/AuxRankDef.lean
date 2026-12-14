import OneYTruth.Gap.AuxSets
import OneYTruth.Gap.AuxClock

/-! Definability of the rank graph in the extended language. -/
namespace OmegaY.PTO.Gap.Aux.Ranking
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}
  {B : Frame K (r+1) (m+1) N R O} {S : Signature K (r+1) (m+1)}

open SetTree (Term interlace Obj Point elem)
variable {X Y Z : Type}
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable {A : SetTree.Arithmetic B.test B.sets}
  [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O] (h : Good B S)

omit [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O] in
theorem raw {v : X → N} {g : X → R} {x d : X → O}
    (a : Term Γ.num v) (b : Term Γ.real g) (c : Term Γ.ord x) (e : Term Γ.ord d) :
    Def B Γ (fun z => reach B (d z) (g z) (x z) (v z)) :=
  ⟨pred 0 0 1 0,fun _ => v,fun _ => g,interlace (fun _ => x) (fun _ => d),
    fun _ => a,fun _ => b,Term.interlace (fun _ => c) (fun _ => e),fun _ => Iff.rfl⟩

include h
omit [Nonempty O] in
theorem le {u v : X → O} (a : Term Γ.ord u) (b : Term Γ.ord v) :
    Def B Γ (fun z => u z ≤ v z) := by
  refine ⟨(F.atom (.below 1 0)).neg,fun _ _ => Classical.arbitrary N,
    fun _ _ => Classical.arbitrary R,interlace (fun _ => u) (fun _ => v),fun _ => Term.const _,
    fun _ => Term.const _,Term.interlace (fun _ => a) (fun _ => b),fun z => ?_⟩
  exact (not_congr (h.lt (v z) (u z))).trans not_lt

variable (first : S.body 0 = body K r m)
include first

theorem point {p : X → Point A} {x d : X → O}
    (v : SetTree.Visible (ground B Γ) p) (a : Term Γ.ord x) (b : Term Γ.ord d) :
    Def B Γ (fun z => rank h first (d z) (elem (p z)) = x z) := by
  obtain ⟨g,t,e⟩ := recover v.1
  have eq (z : X) : names B (p z).graph.rel (g z) := congrArg Subtype.val (congrFun e z)
  have f : Def B Γ (fun z => reach B (d z) (g z) (x z) (p z).root ∧
      ∀ u, reach B (d z) (g z) u (p z).root → x z ≤ u) := by
    refine (raw v.2 t a b).and (allO ?_)
    intro Y Δ π m y c
    exact (raw (m.num v.2) (m.real t) c (m.ord b)).imp (le h (m.ord a) c)
  exact f.congr fun z => (rank_iff h first (eq z) (d z) (x z)).symm

theorem graph {f : X → Obj A} {x d : X → O}
    (v : Object Γ f) (a : Term Γ.ord x) (b : Term Γ.ord d) :
    Def B Γ (fun z => rank h first (d z) (f z) = x z) := by
  have q : Def B Γ (fun z => ∃ u, f z = u ∧ rank h first (d z) u = x z) := by
    refine exPoint h ?_
    intro Y Δ π m p l
    exact (arithmetic h (v.test _ (m.ground B) p l)).and (point h first l (m.ord a) (m.ord b))
  exact q.congr fun _ => by simp

#print axioms graph
end OmegaY.PTO.Gap.Aux.Ranking
