import OneYTruth.Gap.HistRec
import OneYTruth.Gap.NameListAmbient

/-! Evaluating a fixed history formula on a set-sized head.
Quantifiers are bounded by the head, including both depth variables. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Function Reduct BoundedDef

variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}

theorem some_phase {P : X → Phase H k → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ u : Y → Phase H k, TermPhase H Δ u → Def V Δ (fun y => P (π y) (u y))) :
    Def V Γ (fun x => ∃ i, P x i) := by
  have d : Def V (up (up Γ BoundedDef.nat) BoundedDef.nat)
      (fun z => ∃ i, P z.1.1 (toLex (i,toLex (z.1.2,z.2)))) := by
    refine some_index ?_
    intro Y Δ π incl v ev
    exact h (fun y => (π y).1.1)
      (fun t p => (((show Term Γ t from .inl p).fst _).fst _).comp π incl)
      (fun y => toLex (v y,toLex ((π y).1.2,(π y).2)))
      ⟨ev.first,ev.rest,((Term.snd Γ _).fst _).comp π incl,(Term.snd _ _).comp π incl⟩
  exact ((d.ex (BoundedDef.numbers H)).ex (BoundedDef.numbers H)).congr fun _ =>
    ⟨fun ⟨_,_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ =>
      ⟨(ofLex (ofLex i).2).1,(ofLex (ofLex i).2).2,(ofLex i).1,t⟩⟩

namespace OldDef.Hist
variable {B : Base} {Ω : Set (X → B.U)}

def extend (B : Base) (J : At k B → Obj B → Prop) : Oracle (k+2) B :=
  fun u z => ∃ i, mark B i = u ∧ J i z

theorem at_mark (J : At k B → Obj B → Prop) :
    (fun i => extend B J (mark B i)) = J := by
  funext i z
  simp [extend,(mark_injective B).eq_iff]

theorem graph_mark {i : X → At k B} (a : TermPhase B.H Ω i)
    {z : X → Obj B} (t : BoundedDef.Term Ω (fun x => (z x).val)) (j : Fin (k+2)) :
    BoundedDef.Def B.V Ω (fun x => mark B (i x) j = z x) := by
  let Y := fun B => At k B × Obj B
  let Δ := NameCode.scope (X:=Y) B Ω (fun x => (i x,z x))
  have l : Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have r : Term Δ (fun _ x => x.2) := t
  exact NameCode.applyAt ((l.tick j).eq r.graph)

theorem Code.bounded (p : Code (k+2)) {s : X → ℕ → Obj B}
    {g : X → At k B → Obj B → Prop} (a : ReadsPhase B.H Ω g)
    (t : ∀ i, BoundedDef.Term Ω (fun x => (s x i).val)) :
    BoundedDef.Def B.V Ω (fun x => p.eval (extend B (g x)) (s x)) := by
  induction p generalizing X with
  | basic p m e => exact BoundedDef.Def.head B.H m (fun i x => s x (e i)) (fun i => t _)
  | neg _ ih => exact (ih a t).neg
  | both _ _ ih jh => exact (ih a t).and (jh a t)
  | read u x =>
    apply some_phase
    intro Y Δ π incl i d
    refine BoundedDef.Def.and ?_ (a π incl d ((t x).comp π incl))
    exact (BoundedDef.Def.finite B.H.carrier (p:=fun j y => mark B (i y) j = s (π y) (u j))
      (fun j => graph_mark d ((t (u j)).comp π incl) j)).congr fun _ => funext_iff.symm
  | ex _ ih =>
    let c := fun z : Obj B => z.val
    have q : ReadsPhase B.H (BoundedDef.up Ω c) (fun x => g x.1) := by
      intro Y Δ π m i z r h
      exact a (Prod.fst ∘ π)
        (fun f e => ((show BoundedDef.Term Ω f from .inl e).fst _).comp π m) r h
    have w := ih (Ω:=BoundedDef.up Ω c) (g:=fun z => g z.1) (s:=fun x : X × Obj B => cons x.2 (s x.1)) q (by
      rintro (_|j)
      · exact BoundedDef.Term.snd Ω c
      exact (t j).fst _)
    exact w.ex (BoundedDef.olds B.H)

theorem Elementary.step {F : Body k} (h : Elementary F) (B : Base) :
    StepPhase B.H (F B) := by
  classical
  intro X Ω p z g a t r
  let Y := fun B => At k B × Obj B
  let Δ := NameCode.scope (X:=Y) B Ω (fun x => (p x,z x))
  have l : Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have w : Term Δ (fun _ x => x.2) := t
  obtain ⟨q,e,b,v⟩ := h l w
  let s := fun x i => if q.used i then e i B (p x,z x) else NatPlus.wObj B.H
  have u (i) : BoundedDef.Term Ω (fun x => (s x i).val) := by
    by_cases k : q.used i
    · simp only [s,if_pos k]
      exact b i k
    simp only [s,if_neg k]
    exact BoundedDef.Term.const _
  refine (q.bounded (s:=s) r u).congr fun x => ?_
  have f := v B (p x,z x) (extend B (g x))
  dsimp only at f
  rw [at_mark] at f
  exact (q.same _ (fun i l => if_pos l)).trans f

#print axioms Elementary.step
end OldDef.Hist
end OmegaY.PTO.Gap.Thin.HeadClock
