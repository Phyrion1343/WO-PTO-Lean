import OneYTruth.Gap.NameRegular

/-!
# Checking an arbitrary represented Tarski relation

With the membership and equality queries for names, each background
Tarski predicate can be compared with a candidate table by looking at
a first disagreement in a concrete tree. Only pairs with matching
arity and legal valuation are compared.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function Parse
open Levels.History Certificates
attribute [local instance] indexOrder
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {k : ℕ}
  {u v w : X → W} {C : Coding H T}

namespace Coding.Computed

theorem two {p : Formula} (m : Matrix false p) (u' : C.Computed Γ u) (v' : C.Computed Γ v) :
    Def V Γ (fun x => EdgeCode.Sat T p (fun j => if j = 0 then u x else v x)) := by
  refine pure (C := C) m _ ?_
  intro i
  by_cases h : i = 0
  · subst i; exact u'
  simp only [if_neg h]; exact v'

theorem three {p : Formula} (m : Matrix false p)
    (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => EdgeCode.Sat T p
      (fun j => if j = 0 then u x else if j = 1 then v x else w x)) := by
  refine pure (C := C) m _ ?_
  intro i
  by_cases h : i = 0
  · subst i; exact u'
  by_cases l : i = 1
  · subst i; exact v'
  simp only [if_neg h,if_neg l]; exact w'

theorem length (u' : C.Computed Γ u) (v' : C.Computed Γ v) :
    Def V Γ (fun x => Graph.OnDomain T (u x) (v x)) :=
  (two (Val.onDomain_matrix 0 1) u' v').congr fun _ => Graph.onDomain_real 0 1

theorem valid (u' : C.Computed Γ u) (v' : C.Computed Γ v) :
    Def V Γ (fun x => Val.FunctionTo T (u x) (v x)) :=
  (two (Val.functionTo_matrix 0 1) u' v').congr fun _ => Val.functionTo_real 0 1

theorem arity (u' : C.Computed Γ u) (v' : C.Computed Γ v) :
    Def V Γ (fun x => Arity T (u x) (v x)) :=
  (two (arity_matrix 0 1) u' v').congr fun _ => arity_real 0 1

theorem entry (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => Graph.Entry T (u x) (v x) (w x)) :=
  (three (Val.entry_matrix 0 1 2) u' v' w').congr fun _ => Graph.entry_real 0 1 2

theorem agreement {R : W → W → Prop} (r : C.Binary R)
    (a : W) (t : W) (h : C.Computed Γ u) :
    Def V Γ (fun x => Agree T a R (Graph.Entry T t) (u x)) := by
  refine all (C := C) (P := fun x v => ∀ n, Graph.OnDomain T v n → Arity T (u x) n →
    Val.FunctionTo T a v → (R (u x) v ↔ Graph.Entry T t (u x) v)) ?_
  refine all (C := C) (P := fun (z : X × Old V) n => Graph.OnDomain T (C.read z.2) n → Arity T (u z.1) n →
    Val.FunctionTo T a (C.read z.2) → (R (u z.1) (C.read z.2) ↔
      Graph.Entry T t (u z.1) (C.read z.2))) ?_
  let old := fun v : Old V => v.val
  have f := (h.fst old).fst old
  have v := (new C Γ).fst old
  have n := new C (up Γ old)
  exact (v.length n).imp ((f.arity n).imp (((const C a).valid v).imp
    ((r f v).iff ((const C t).entry f v))))

end Coding.Computed

namespace Model
variable {Y F J N : Type}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P} (M : Model H k S P)
  {R : S.Obj → S.Obj → Prop}
include M

theorem differences (q : Query S C) (r : C.Binary R) (a t : S.Obj) :
    Differences P a R (Graph.Entry P t) := by
  intro b _ h
  have d : C.Unary (fun f => Mem P f b ∧ ¬Agree P a R (Graph.Entry P t) f) := by
    refine Coding.Unary.old ?_
    intro Y Δ u e
    exact (e.mem (Coding.Computed.const C b)).and (e.agreement r a t).neg
  obtain ⟨f,⟨m,l⟩,earlier⟩ := M.least q d h
  exact ⟨f,m,l,
    fun u j path => Classical.byContradiction fun n => earlier 3 _ path ⟨j,n⟩,
    fun u j path => Classical.byContradiction fun n => earlier 5 _ path ⟨j,n⟩⟩

theorem certificates (q : Query S C)
    (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R)
    (i : Index H k) :
    ∃ g, Mem P g (M.level (finish H i)) ∧ Runs P (M.idx i) g (M.level i) := by
  have ok (j : Index H k) : ∃ R, M.Generation j R ∧ M.Tests j R := by
    obtain ⟨R,h,t⟩ := gen j
    exact ⟨R,h,fun _ _ _ _ _ => M.differences q t _ _⟩
  rw [M.rows.member]
  exact M.cover q ok i

theorem exhaustion (x : S.Obj) : ∃ i : Index H k, Mem P x (M.level i) := by
  obtain ⟨u,rfl⟩ := S.onto x
  exact ⟨advance H (S.stage u),(M.level_show _ _).mpr ⟨u,advance_gt H _,rfl⟩⟩

theorem constructible (q : Query S C)
    (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R) (x : S.Obj) :
    ∃ i g a, Head.Ord P i ∧ Runs P i g a ∧ Mem P x a := by
  obtain ⟨i,m⟩ := M.exhaustion x
  obtain ⟨g,_,r⟩ := M.certificates q gen i
  exact ⟨_,_,_,r.1,r,m⟩

#print axioms differences
#print axioms certificates
#print axioms constructible
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
