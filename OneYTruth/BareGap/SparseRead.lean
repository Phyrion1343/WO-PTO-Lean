import OneYTruth.BareGap.SparseRecords

/-! Reading the assembled history in the tree model. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Packed
open SetTree (Term Visible)
variable {X : Type} {Γ : Ctx N R O X}
variable [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O] {c : Codes r}
    (h : StepModel B (program c))
include h
theorem flat_def {s t z : X → Obj A}
    (l : Object Γ s) (m : Object Γ t) (n : Object Γ z) (q : Script.Form 1) (d : O) :
    Def B Γ (fun x => flat A q (toLex ![s x,t x]) (z x)) := by
  have g := h.plain
  have f : Def B Γ (fun x => ∃ p, s x = p ∧ ∃ b, t x = b ∧ ∃ w, z x = w ∧
      flat A q (toLex ![p,b]) w) := by
    refine exPoint g ?_
    intro Y Δ π b p j
    refine (arithmetic g (l.test _ (b.ground B) p j)).and (exPoint g ?_)
    intro Z Θ σ k u y
    refine (arithmetic g (m.test _ ((b.trans k).ground B) u y)).and (exPoint g ?_)
    intro T Φ τ r w v
    have l' := (b.trans k).trans r
    refine (arithmetic g (n.test _ (l'.ground B) w v)).and ?_
    let f := ![p ∘ σ ∘ τ,u ∘ τ,w]
    have ok (j' : Fin 3) : Visible (ground B Φ) (f j') := by
      fin_cases j'
      · exact j.comp ((k.trans r).ground B)
      · exact y.comp (r.ground B)
      exact v
    exact flatPoints ok q d
  exact f.congr fun _ => by simp

theorem merged_def {s t z : X → Obj A}
    (l : Object Γ s) (m : Object Γ t) (n : Object Γ z) (d e : O) :
    Def B Γ (fun x => merged B c d e (s x) (t x) (z x)) := by
  refine (flat_def h l m n _ d).or ?_
  have f := Tower.someFin (B:=B) (Γ:=Γ)
    (Q:=fun x i => hit B i d e ![s x,t x,z x]) (Set.finite_univ (α:=Fin (r+1)))
  refine (f ?_).congr fun _ => by simp
  intro i _
  apply exO
  intro Y Δ π b a u
  exact readable h (l.comp (b.ground B)) (m.comp (b.ground B)) (n.comp (b.ground B)) u i d e

open Script
theorem asClass (d e : O) :
    ∃ y : Tower.U B A, ∀ s t z, Tower.mem (.inl (wrap ![s,t] z)) y ↔ merged B c d e s t z := by
  let P := fun w : Obj A => ∃ s t z, wrap ![s,t] z = w ∧ merged B c d e s t z
  have f : Class (B:=B) P := by
    intro X Γ w a
    unfold P comp
    apply exObj h.plain
    intro Y Δ π l s u
    apply exObj h.plain
    intro Z Θ σ m t b
    apply exObj h.plain
    intro T Φ τ n z k
    have sm := u.comp ((m.trans n).ground B)
    have tm := b.comp (n.ground B)
    have j : Object Φ (fun x => wrap ![s (σ (τ x)),t (τ x)] (z x)) :=
      sm.pair (tm.pair k)
    exact (arithmetic h.plain (j.eq (a.comp ((l.trans (m.trans n)).ground B)))).and
      (merged_def h sm tm k d e)
  obtain ⟨y,p⟩ := Tower.classObj f
  refine ⟨y,fun s t z => (p _).trans ?_⟩
  constructor
  · rintro ⟨w,⟨u,v,l,a,r⟩,b⟩
    obtain ⟨eq,rfl⟩ := wrap_inj (a.trans (Sum.inl.inj b).symm)
    have x : u = s := congrFun eq 0
    have y : v = t := congrFun eq 1
    rwa [← x,← y]
  intro r
  exact ⟨_,⟨s,t,z,rfl,r⟩,rfl⟩


open Thin Reduct Uniform HeadClock HeadClock.OldDef HeadClock.OldDef.Hist
open HeadClock.NameEval.Schedule HeadClock.NameEval.Schedule.Blocks
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {D : Base} {c : Codes r}

open Script
omit h in
theorem readable_phase
    (g : StepModel B (program c)) (d e : O) (L : Tower.HeadClass B A) :
    ReadsPhase (L.head g.plain) (X:=Unit) ∅
      (fun _ => records (D:=source g.plain L) (L.inside g.plain) c d e) := by
  let D := source g.plain L
  let G : Aux.Copy D.H B A := L.inside g.plain
  obtain ⟨y,h⟩ := asClass (A:=A) g d e
  have im (z : OldDef.Obj D) : z.val = Sum.inl (G.j z) :=
    congrArg Subtype.val ((L.copy _).apply_symm_apply z).symm
  have atKey (i : At 0 D) (z : OldDef.Obj D) :
      Mem D.V (bundle D (mark D i) z).val y ↔ records G c d e i z := by
    rw [im,wrapped G]
    have v := h (stamp G i 0) (stamp G i 1) (G.j z)
    unfold merged at v
    rw [eta2] at v
    exact v
  intro X Γ π m i z a b
  let f := fun u : OldDef.Obj D => u.val
  have u : BoundedDef.Def D.V (BoundedDef.up Γ f) (fun x =>
      bundle D (mark D (i x.1)) (z x.1) = x.2 ∧ Mem D.V x.2.val y) :=
    (bundle_def (B:=D) (a.fst f) (b.fst f) (BoundedDef.Term.snd Γ f)).and
      (BoundedDef.Def.mem (BoundedDef.Term.snd Γ f) (BoundedDef.Term.const y))
  refine (u.ex (BoundedDef.olds D.H)).congr fun x => Iff.trans ?_ (atKey (i x) (z x))
  exact ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩


end OmegaY.PTO.Gap.Aux.Joint.Sparse
