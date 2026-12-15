import OneYTruth.BareGap.Equation

/-! Definability of the stage test and of each stored triple in the auxiliary language. This gives induction for disagreement on old objects. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

open SetTree (Term Visible)
variable {X : Type} {Γ : Ctx N R O X}

theorem onPoints {p : Fin 3 → X → Point A}
    (l : ∀ j, Visible (ground B Γ) (p j)) {a : X → O} (u : Term Γ.ord a)
    (i : Fin (r+1)) (d e : O) :
    Def B Γ (fun x => dataAt B i d e (a x) (fun j => elem (p j x))) := by
  choose g t f using fun j => recover (l j).1
  let loc (n : ℕ) : Fin 3 := if h : n < 3 then ⟨n,h⟩ else 0
  let os (j : ℕ) := if j = 0 then a else if j = 1 then fun _ => d else fun _ => e
  have o (j) : Term Γ.ord (os j) := by
    unfold os
    split_ifs
    · exact u
    · exact Term.const _
    exact Term.const _
  let ns := fun j x => (p (loc j) x).root
  let rs := fun j => g (loc j)
  refine ⟨query i,ns,rs,os,fun j => (l _).2,fun j => t _,o,fun x => ?_⟩
  have key (j : Fin 3) : regular B (env ns rs os x) j.val (elem (p j x)) := by
    refine ⟨_,?_,rfl⟩
    simp only [represents,env,ns,rs,loc,dif_pos j.isLt,and_true]
    exact congrArg Subtype.val (congrFun (f j) x)
  exact query_spec (x:=fun j => elem (p j x)) key

def available (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    [LinearOrder O] (d : O) (x : Obj A) (a : O) :=
  ∃ b, b < a ∧ Reach.fits d x b

variable [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O] {c : Codes r}
    (h : StepModel B (program c))
include h

theorem readable {s t z : X → Obj A} {a : X → O}
    (l : Object Γ s) (m : Object Γ t) (n : Object Γ z)
    (u : Term Γ.ord a) (i : Fin (r+1)) (d e : O) :
    Def B Γ (fun x => dataAt B i d e (a x) ![s x,t x,z x]) := by
  have g := h.plain
  have f : Def B Γ (fun x => ∃ p, s x = p ∧ ∃ q, t x = q ∧ ∃ w, z x = w ∧
      dataAt B i d e (a x) ![p,q,w]) := by
    refine exPoint g ?_
    intro Y Δ π b p j
    refine (arithmetic g (l.test _ (b.ground B) p j)).and (exPoint g ?_)
    intro Z Θ σ k q y
    refine (arithmetic g (m.test _ ((b.trans k).ground B) q y)).and (exPoint g ?_)
    intro T Φ τ r w v
    have l' := (b.trans k).trans r
    refine (arithmetic g (n.test _ (l'.ground B) w v)).and ?_
    let f := ![p ∘ σ ∘ τ,q ∘ τ,w]
    have ok (j' : Fin 3) : Visible (ground B Φ) (f j') := by
      fin_cases j'
      · exact j.comp ((k.trans r).ground B)
      · exact y.comp (r.ground B)
      exact v
    exact (onPoints ok (l'.ord u) i d e).congr fun x => by
      have eq : (fun j => elem (f j x)) =
          ![elem (p (σ (τ x))),elem (q (τ x)),elem (w x)] := by
        funext j; fin_cases j <;> rfl
      rw [eq]; rfl
  exact f.congr fun _ => by simp

theorem usable {t : X → Obj A} {a : X → O} (m : Object Γ t)
    (u : Term Γ.ord a) (d : O) : Def B Γ (fun x => available B d (t x) (a x)) := by
  have g := h.plain
  have f : Def B Γ (fun x => ∃ q, t x = q ∧ available B d q (a x)) := by
    refine exPoint g ?_
    intro Y Δ π k q y
    refine (arithmetic g (m.test _ (k.ground B) q y)).and ?_
    obtain ⟨b,tb,v⟩ := recover y.1
    have eq (z : Y) : Ranking.names B (q z).graph.rel (b z) :=
      congrArg Subtype.val (congrFun v z)
    apply exO
    intro Z Θ σ j a' l
    have lt : Def B Θ (fun z => a' z < a (π (σ z))) := by
      refine ⟨.atom (.below 0 1),fun _ _ => Classical.arbitrary N,fun _ _ => Classical.arbitrary R,
        SetTree.interlace (fun _ => a') (fun _ => a ∘ π ∘ σ),fun _ => Term.const _,
        fun _ => Term.const _,Term.interlace (fun _ => l) (fun _ => (k.trans j).ord u),fun z => ?_⟩
      exact h.lt _ _
    exact (lt.and (Ranking.raw (j.num y.2) (j.real tb) l (Term.const d))).congr
      fun z => and_congr Iff.rfl (Reach.fits_iff h (paired c) (eq (σ z)) d (a' z)).symm
  exact f.congr fun _ => by simp

def stable (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin (r+1)) (d e : O) (t : Obj A) :=
  ∀ (s z : Obj A) (a : O), available B d t a → hit B i d e ![s,t,z] → dataAt B i d e a ![s,t,z]

theorem stable_class (i : Fin (r+1)) (d e : O) : Class (B:=B) (stable (A:=A) B i d e) := by
  intro X Γ f l
  unfold comp stable
  apply allObj h.plain
  intro Y Δ π b s m
  apply allObj h.plain
  intro Z Θ σ k z n
  apply allO
  intro T Φ τ r a u
  have sm := m.comp ((k.trans r).ground B)
  have tm := l.comp (((b.trans k).trans r).ground B)
  have zm := n.comp (r.ground B)
  refine (usable h tm u d).imp (Def.imp ?_ (readable h sm tm zm u i d e))
  apply exO
  intro U Ψ ν y a' l'
  exact readable h (sm.comp (y.ground B)) (tm.comp (y.ground B)) (zm.comp (y.ground B)) l' i d e

#print axioms stable_class
end Packed
end OmegaY.PTO.Gap.Aux.Joint
