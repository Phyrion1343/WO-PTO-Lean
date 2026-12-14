import OneYTruth.Gap.AuxEquation

/-! The solution is definable for use in separation. This statement
does not assume an external well-order on the stages. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Script
open SetTree (Obj Point elem Edge Link Diagram Bisim Same)
variable {B : Frame K 2 (m+1) N R O} {A : SetTree.Arithmetic B.test B.sets}
  {v : Val N R O}


open SetTree (Term interlace)
variable {X : Type} {Γ : Ctx N R O X}

theorem row_point {u : X → Lex (Keys K O)} {d : X → O} {q : X → Point A}
    (l : ∀ i, Term Γ.ord (fun x => ofLex (u x) i))
    (b : Term Γ.ord d) (w : SetTree.Visible (ground B Γ) q) :
    Def B Γ (fun x => Joint.row B (d x) (u x) (elem (q x))) := by
  obtain ⟨g,t,e⟩ := recover w.1
  let os (i : ℕ) := if h : i < K+1 then (fun x => ofLex (u x) ⟨i,h⟩) else d
  have h (i) : Term Γ.ord (os i) := by
    unfold os
    split
    · exact l _
    exact b
  refine ⟨query,fun _ x => (q x).root,fun _ => g,os,fun _ => w.2,fun _ => t,h,fun x => ?_⟩
  let v := env (fun _ x => (q x).root) (fun _ => g) os x
  have k : represents B v 0 (q x) := ⟨congrArg Subtype.val (congrFun e x),rfl⟩
  have j : v.ord ∘ keys K = ofLex (u x) := by
    funext i
    simp only [v,env,comp_apply,keys,os,dif_pos i.isLt]
  have s : v.ord (K+1) = d x := by simp [v,env,os]
  rw [query_iff k,j,s,toLex_ofLex]

variable [LinearOrder O] [Nonempty N] [Nonempty O] [Nonempty R]
  {S : Signature K 2 (m+1)} (h : Good B S)
include h in
theorem row_def {u : X → Lex (Keys K O)} {d : X → O} {q : X → Obj A}
    (l : ∀ i, Term Γ.ord (fun x => ofLex (u x) i))
    (b : Term Γ.ord d) (w : Object Γ q) :
    Def B Γ (fun x => Joint.row B (d x) (u x) (q x)) := by
  have f : Def B Γ (fun x => ∃ z, q x = z ∧ Joint.row B (d x) (u x) z) := by
    refine exPoint h ?_
    intro Y Δ π m p j
    exact (arithmetic h (w.test _ (m.ground B) p j)).and
      (row_point (u:=u ∘ π) (fun i => m.ord (l i)) (m.ord b) j)
  exact f.congr fun _ => by simp

open Thin Reduct Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
variable {U : Type} {V : ℕ → U → U → Prop} {C : Frame (K+1) 2 1 N R O}
  {D : SetTree.Arithmetic C.test C.sets} {f : Form (K+1)}
  (g : Good C (laws f)) (d : O) (j : Old V → Obj D) (H : HeadData V)

noncomputable def clock := Ranking.clock g (first f) d j H

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem recursor (inc : ∀ x y, Mem (part V) x y → SetTree.mem (j x) (j y))
    (F : HeadClock.Phase H K → Obj D → (HeadClock.Phase H K → Obj D → Prop) → Prop)
    (rep : ∀ i z J,
      f.eval SetTree.mem (Ranking.rank g (first f) d) J (fun _ => z)
        (addr (ofLex (clock g d j H i))) ↔ F i z (fun y => J (clock g d j H y))) :
    letI := numOrder H
    let R := fun i => Joint.row C (A:=D) d (clock g d j H i)
    ∀ i z, R i z ↔ F i z (prev R i) := by
  letI := numOrder H
  let v := clock g d j H
  have lt : StrictMono v := Ranking.strict g (first f) d j inc H
  intro R i z
  have e : (fun y => prev (Joint.row C (A:=D) d) (v i) (v y)) = prev R i :=
    funext fun _ => funext fun _ => propext (and_congr lt.lt_iff_lt Iff.rfl)
  exact (equation g (v i) z d).trans ((and_iff_right (Ranking.legal g (first f) d j inc H i)).trans
    ((rep i z _).trans (by rw [← e])))

#print axioms recursor
#print axioms row_def
end Script
end OmegaY.PTO.Gap.Aux
