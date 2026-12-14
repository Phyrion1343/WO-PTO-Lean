import OneYTruth.Gap.SetTreeProduct

/-! Finite lexicographic powers inherit definable minimization. -/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem

namespace SecondCase
open Thin.HeadClock Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {Γ : Set (X → Model A)} {Δ : Set (Y → Model A)} {Θ : Set (Z → Model A)}
  {I J : Type} {a b : Obj A} {P Q : X → Prop} {p : Data a b}
  {π : Y → X} {ρ : Z → Y} {k n : ℕ}

variable {T : Words A I} {S : Words A J} [LinearOrder I] [LinearOrder J]

theorem Track.equiv (h : Track a b I T) (e : J ≃ I)
    (lt : ∀ x y, e x < e y ↔ x < y)
    (terms : ∀ {X : Type} {Γ : Set (X → Model A)} (j : X → J), T Γ (e ∘ j) ↔ S Γ j) :
    Track a b J S := by
  have back {X : Type} {Γ : Set (X → Model A)} {i : X → I} (l : T Γ i) :
      S Γ (e.symm ∘ i) := by
    apply (terms _).mp
    simpa only [← comp_assoc,e.self_comp_symm,id_comp]
  refine ⟨fun Γ j => (terms _).mp (h.const Γ (e j)),?_,?_,?_,?_,?_⟩
  · intro X Y Γ Δ π j l m
    exact (terms _).mp (h.comp (i := e ∘ j) ((terms _).mpr l) m)
  · intro X Γ f g u v
    exact (h.less ((terms _).mpr u) ((terms _).mpr v)).congr (fun _ => lt _ _)
  · obtain ⟨c,j,d⟩ := h.code
    exact ⟨c ∘ e,j.comp e.injective,fun l r => d ((terms _).mpr l) r⟩
  · intro X Γ P d
    have q : Test Γ (fun x => ∃ i, P x (e.symm i)) :=
      h.some (P := fun x i => P x (e.symm i)) fun π m i t => d π m _ (back t)
    exact q.congr fun _ => e.symm.surjective.exists.symm
  intro P d ex
  obtain ⟨i,r,s⟩ := h.min (P := fun i => P (e.symm i)) (fun i l => d _ (back l))
    (e.symm.surjective.exists.mp ex)
  refine ⟨_,r,fun j l q => s (e j) ?_ (by simpa using q)⟩
  simpa using (lt j _).mpr l

def vecWords (T : Words A I) (n : ℕ) : Words A (Lex (Fin n → I)) :=
  fun Γ f => ∀ t, T Γ (fun x => ofLex (f x) t)

def unpack (I : Type) (n : ℕ) :
    Lex (Fin (n+1) → I) ≃ Lex (I × Lex (Fin n → I)) where
  toFun f := toLex (ofLex f 0,toLex fun i => ofLex f i.succ)
  invFun x := toLex (Fin.cons (ofLex x).1 (ofLex (ofLex x).2))
  left_inv f := by
    apply ofLex.injective
    funext i
    cases i using Fin.cases <;> simp
  right_inv x := by
    simp
    rfl

theorem unpack_lt (f g : Lex (Fin (n+1) → I)) : unpack I n f < unpack I n g ↔ f < g := by
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (l|⟨e,i,u,v⟩)
    · exact ⟨0,fun j h => (Fin.not_lt_zero _ h).elim,l⟩
    refine ⟨i.succ,?_,v⟩
    intro j hj
    cases j using Fin.cases with
    | zero => exact e
    | succ t => exact u t (Fin.succ_lt_succ_iff.mp hj)
  rintro ⟨i,u,v⟩
  cases i using Fin.cases with
  | zero => exact .inl v
  | succ t =>
    exact .inr ⟨u 0 (Fin.succ_pos _), t, fun j l => u j.succ (Fin.succ_lt_succ_iff.mpr l),v⟩

theorem Track.power (h : Track a b I T) (p : Data a b) (n : ℕ) :
    Track a b (Lex (Fin n → I)) (vecWords T n) := by
  induction n with
  | zero =>
    let j : Lex (Fin 0 → I) := toLex Fin.elim0
    let z : Old (rel a b) := ⟨p.head.omega,p.head.shared⟩
    have eq (x y : Lex (Fin 0 → I)) : x = y := ofLex.injective (funext fun t => t.elim0)
    refine ⟨fun Γ _ t => t.elim0,fun _ _ t => t.elim0,?_,?_,?_,?_⟩
    · intro X Γ i k _ _
      exact (BoundedDef.Def.eq (BoundedDef.Term.const z.val) (.const z.val)).neg.congr
        fun _ => by simp
    · exact ⟨fun _ => z,fun x y _ => eq x y,fun _ q =>
        (BoundedDef.Def.eq q (.const z.val)).congr fun _ => Subtype.val_inj⟩
    · intro X Γ P d
      exact (d id (fun _ h => Or.inl h) (fun _ => j) (fun t => t.elim0)).congr fun x =>
        ⟨fun r => ⟨j,r⟩,fun ⟨i,q⟩ => eq i j ▸ q⟩
    · intro P d ex
      obtain ⟨i,u⟩ := ex
      exact ⟨i,u,fun y l => (l.ne (eq y i)).elim⟩
  | succ n ih =>
    refine (h.prod p ih).equiv (unpack I n) unpack_lt ?_
    intro X Γ f
    refine ⟨fun d t => ?_,fun d => ⟨d 0, fun i => d i.succ⟩⟩
    cases t using Fin.cases with
    | zero => exact d.1
    | succ i => exact d.2 i

theorem phaseTrack (p : Data a b) (k : ℕ) :
    letI := numOrder p.head
    Track a b (Phase p.head k) (fun Γ i => TermPhase p.head Γ i) := by
  letI := numOrder p.head
  have h := ((numeric p).prod p ((ordinal p).power p (k+1))).prod p ((numeric p).prod p (numeric p))
  exact h.equiv (Equiv.refl _) (fun _ _ => Iff.rfl) fun _ =>
    ⟨fun ⟨⟨l,u⟩,v,w⟩ => ⟨l,u,v,w⟩,fun t => ⟨⟨t.lead,t.ords⟩,t.depth,t.slot⟩⟩

#print axioms phaseTrack

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
