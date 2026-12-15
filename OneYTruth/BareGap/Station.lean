import OneYTruth.BareGap.Occupied

/-! A definable family of positions where the guarded equation may be used. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Packed
open SetTree (Term Visible)
variable {X : Type} {Γ : Ctx N R O X}

theorem rank_read {v : X → N} {g : X → R} {x d : X → O}
    (i : Fin (r+1)) (a : Term Γ.num v) (b : Term Γ.real g)
    (c : Term Γ.ord x) (e : Term Γ.ord d) :
    Def B Γ (fun z => hits B i (d z) (g z) (x z) (v z)) :=
  ⟨checkAt i 0 0 1 0,fun _ => v,fun _ => g,SetTree.interlace (fun _ => x) (fun _ => d),
    fun _ => a,fun _ => b,Term.interlace (fun _ => c) (fun _ => e),fun _ => Iff.rfl⟩

def available (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    [LinearOrder O] (i : Fin (r+1)) (d : O) (x : Obj A) (a : O) :=
  ∃ b, b < a ∧ Fit.fits i d x b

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
    (u : Term Γ.ord a) (i : Fin (r+1)) (d : O) : Def B Γ (fun x => available B i d (t x) (a x)) := by
  have g := h.plain
  have f : Def B Γ (fun x => ∃ q, t x = q ∧ available B i d q (a x)) := by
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
    exact (lt.and (rank_read i (j.num y.2) (j.real tb) l (Term.const d))).congr
      fun z => and_congr Iff.rfl (Fit.fits_iff i h (paired c) (eq (σ z)) d (a' z)).symm
  exact f.congr fun _ => by simp

def stable (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin (r+1)) (d e : O) (t : Obj A) :=
  ∀ (s z : Obj A) (a : O), available B i d t a → station B i d a → hit B i d e ![s,t,z] → dataAt B i d e a ![s,t,z]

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
  refine (usable h tm u i d).imp (Def.imp ?_ (Def.imp ?_ (readable h sm tm zm u i d e)))
  · unfold station
    apply exR
    intro U Ψ ν y r' l'
    apply exN
    intro W Χ ρ v x' a'
    exact rank_read i a' (v.real l') ((y.trans v).ord u) (Term.const d)
  apply exO
  intro U Ψ ν y a' l'
  exact readable h (sm.comp (y.ground B)) (tm.comp (y.ground B)) (zm.comp (y.ground B)) l' i d e


end OmegaY.PTO.Gap.Aux.Joint.Sparse
