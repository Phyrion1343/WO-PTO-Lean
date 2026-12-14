import OneYTruth.Gap.ScriptClass

/-! Packing a joint row as a parameter of a bounded formula. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function Thin Reduct HeadClock
open HeadClock.OldDef HeadClock.OldDef.Hist

variable {K k : ℕ} {N R O X : Type} {B : Base}

noncomputable def bundle (B : Base) : ∀ {n : ℕ}, (Fin n → Obj B) → Obj B → Obj B
  | 0,_,z => z
  | _+1,u,z => NameCode.pair B.H (u 0) (bundle B (Fin.tail u) z)

theorem bundle_graph {Y : Base → Type} {Γ : OldDef.Ctx Y}
    {u : ∀ B, Y B → Fin k → Obj B} {z : Var Y}
    (a : ∀ i, GraphOf Γ (fun B x => u B x i)) (b : GraphOf Γ z) :
    GraphOf Γ (fun B x => bundle B (u B x) (z B x)) := by
  induction k with
  | zero => exact b
  | succ k ih =>
    simp only [bundle]
    exact NameCode.pair_graph (a 0) (ih (u:=fun B y => Fin.tail (u B y)) (fun j => a j.succ))

set_option maxHeartbeats 800000 in
theorem bundle_def {Γ : Set (X → B.U)} {p : X → At k B} {z w : X → Obj B}
    (a : TermPhase B.H Γ p) (t : BoundedDef.Term Γ (fun x => (z x).val))
    (e : BoundedDef.Term Γ (fun x => (w x).val)) :
    BoundedDef.Def B.V Γ (fun x => bundle B (mark B (p x)) (z x) = w x) := by
  let Y := fun B => At k B × Obj B × Obj B
  let Δ := NameCode.scope (X:=Y) B Γ (fun x => (p x,z x,w x))
  have l : Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have u : Term Δ (fun _ x => x.2.1) := t
  have v : Term Δ (fun _ x => x.2.2) := e
  exact NameCode.applyAt ((bundle_graph (Y:=Y) (Γ:=Δ) (k:=k+2) (u:=fun B x => mark B x.1) (z:=fun _ x => x.2.1) l.tick u.graph).eq v.graph)

variable {C : Frame (K+1) 2 1 N R O} {D : SetTree.Arithmetic C.test C.sets}
  {q : Form (K+1)}

theorem wrap_image (G : Aux.Copy B.H C D) (u : Fin k → Obj B) (z : Obj B) :
    G.j (bundle B u z) = wrap (G.j ∘ u) (G.j z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bundle,wrap,G.pair (NameCode.pair_spec _ _ _),ih]
    rfl

theorem reads [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    (g : Good C (laws q)) (d : O) (L : Tower.HeadClass C D) :
    ReadsPhase (L.head g) (X:=Unit) ∅ (fun _ i z =>
      Joint.row C d (clock g d (L.inside g).j (L.head g) i) ((L.inside g).j z)) := by
  let B : Base := ⟨_,L.rel g,L.head g⟩
  let G : Aux.Copy B.H C D := L.inside g
  obtain ⟨y,h⟩ := joint_class (D:=D) g d
  have im (z : Obj B) : z.val = Sum.inl (G.j z) := by
    exact congrArg Subtype.val ((L.copy _).apply_symm_apply z).symm
  have atKey (i : At K B) (z : Obj B) :
      Mem B.V (bundle B (mark B i) z).val y ↔
        Joint.row C d (clock g d G.j B.H i) (G.j z) := by
    rw [im,wrap_image G]
    exact h (G.j ∘ mark B i) (G.j z)
  intro X Γ π m i z a b
  let c := fun u : Obj B => u.val
  have f : BoundedDef.Def B.V (BoundedDef.up Γ c) (fun x =>
      bundle B (mark B (i x.1)) (z x.1) = x.2 ∧ Mem B.V x.2.val y) :=
    (bundle_def (B:=B) (a.fst c) (b.fst c) (BoundedDef.Term.snd Γ c)).and
      (BoundedDef.Def.mem (BoundedDef.Term.snd Γ c) (BoundedDef.Term.const y))
  refine (f.ex (BoundedDef.olds B.H)).congr fun x => Iff.trans ?_ (atKey (i x) (z x))
  exact ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

#print axioms reads
end OmegaY.PTO.Gap.Aux.Script
