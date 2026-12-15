import OneYTruth.BareGap.Records

/-! A bounded read of the full history. Each stored triple has three independently quantified graph representatives. -/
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

theorem flatPoints {p : Fin 3 → X → Point A}
    (l : ∀ j, Visible (ground B Γ) (p j)) (q : Script.Form 1) (d : O) :
    Def B Γ (fun x => flat A q (toLex ![elem (p 0 x),elem (p 1 x)]) (elem (p 2 x))) := by
  choose g t f using fun j => recover (l j).1
  let loc (n : ℕ) : Fin 3 := if h : n < 3 then ⟨n,h⟩ else 0
  let ns := fun j x => (p (loc j) x).root
  let rs := fun j => g (loc j)
  refine ⟨applyTo F.bot q,ns,rs,fun _ _ => d,fun j => (l _).2,fun j => t _,
    fun _ => Term.const _,fun x => ?_⟩
  have key (j : Fin 3) : regular B (env ns rs (fun _ _ => d) x) j.val (elem (p j x)) := by
    refine ⟨_,?_,rfl⟩
    simp only [represents,env,ns,rs,loc,dif_pos j.isLt,and_true]
    exact congrArg Subtype.val (congrFun (f j) x)
  exact apply_spec (x:=fun j => elem (p j x)) (J:=fun _ _ => False)
    (fun _ _ _ _ _ _ _ => Iff.rfl) q rfl rfl key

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

def merged (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (c : Codes r) (d e : O) (s t z : Obj A) :=
  flat A c.early (toLex ![s,t]) z ∨ ∃ i, hit B i d e ![s,t,z]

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

#print axioms asClass
end Packed
end OmegaY.PTO.Gap.Aux.Joint
