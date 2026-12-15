import OneYTruth.BareGap.UnitChart
import OneYTruth.Gap.AuxClassCopy

/-! Both graphs at one block exist in the finite class extension of
the background. Only comprehension with number and real parameters
is used to form the two classes. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux

namespace Shell
open SetTree (Expr)
variable {K r m : ℕ} {N R O : Type} {C : Frame K r m N R O}
  {D : SetTree.Arithmetic C.test C.sets}
  [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  (L : Tower.HeadClass C D) (h : Plain C)

theorem collect (P : Old (L.rel h) → Prop)
    (d : ∀ {X : Type} {Γ : Ctx N R O X} {u : X → Old (L.rel h)},
      Object Γ ((L.inside h).j ∘ u) → Def C Γ (P ∘ u)) :
    ∃ g, Collect (L.rel h) P g := by
  let G := L.inside h
  have k : Class (B:=C) (fun b => ∃ z, G.j z = b ∧ P z) := by
    intro X Γ f v
    refine G.ex h (P:=fun x z => G.j z = f x ∧ P z) ?_
    intro Y Δ π e z w
    exact (Aux.arithmetic h (w.eq (v.comp (e.ground C)))).and (d w)
  obtain ⟨g,q⟩ := Tower.classObj k
  have iden (x : Old (L.rel h)) : x.val = Sum.inl (G.j x) := by
    obtain ⟨y,rfl⟩ := (L.copy (L.height h)).surjective x
    simp only [G,Tower.HeadClass.inside,Equiv.symm_apply_apply]
    rfl
  refine ⟨g,fun x => (q x).trans ?_⟩
  constructor
  · rintro ⟨b,⟨z,rfl,p⟩,rfl⟩
    exact ⟨z,iden z,p⟩
  rintro ⟨z,rfl,p⟩
  exact ⟨_,⟨z,rfl,p⟩,iden z⟩

def logCode : Formula :=
  .ex 0 (.ex 1 (.ex 2 (.and (Levels.history Truth.checks) (bel 3 1))))

theorem log_matrix : Matrix false logCode :=
  .exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (.both (Levels.Syntax.history_matrix _) (.mem _ _))))

theorem log : ∃ g, Collect (L.rel h) LogEntry g := by
  apply collect L h
  intro X Γ u v
  refine ((L.inside h).matrix h (σ := fun x _ => u x) log_matrix (fun _ => v)).congr ?_
  intro x
  simp (disch := decide) only [comp_apply,LogEntry,EdgeCode.Sat,logCode,Real,
    Levels.history_real (Truth.checked _),bel,Mem,update_self,update_of_ne]

def graphCode : Formula :=
  .ex 0 (.and (Index.ordinal 0) (Index.triple 4 3 0 0))

theorem graph_matrix : Matrix false graphCode :=
  .exists' _ rfl (.both (Index.Pure.ordinal_matrix _)
    (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))

theorem graph (z : Old (L.rel h)) : ∃ g, Collect (L.rel h) (IdentityEntry z) g := by
  apply collect L h
  intro X Γ u v
  let σ := fun (x : X) (i : ℕ) => if i = 3 then z else u x
  have ok (i) : Object Γ (fun x => (L.inside h).j (σ x i)) := by
    unfold σ
    split_ifs
    · exact Expr.const _ _
    exact v
  refine ((L.inside h).matrix h (σ:=σ) graph_matrix ok).congr ?_
  intro x
  simp (disch := decide) only [comp_apply,IdentityEntry,EdgeCode.Sat,graphCode,Real,
    Index.ordinal_real,Index.triple_real,update_self,update_of_ne,σ,if_true,if_neg]

#print axioms log
#print axioms graph
end Shell
end OmegaY.PTO.Gap.Thin.Bare
