import OneYTruth.Gap.SetTreeLTriangle

/-!
# Definability and closure under evaluation of a constructible description
-/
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
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {i j x y z u v d t : Obj A} {p q o : X → Obj A}

theorem history_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => Runs (V A) (f t) (g t) (k t)) := by
  refine Def.real (Levels.Syntax.history_matrix checks)
    (fun i => if i = 0 then f else if i = 1 then g else k)
    (by intro i; split_ifs <;> assumption) ?_
  exact fun x => (Levels.history_real (checked _)).trans ((core_L A).history_absolute _ _ _)

theorem append_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => Val.Append (V A) (f t) (g t) (k t)) := by
  refine Def.real (Val.append_matrix 0 1 2)
    (fun i => if i = 0 then f else if i = 1 then g else k)
    (by intro i; split_ifs <;> assumption) ?_
  exact fun x => (Val.append_real _ _ _).trans
    (Pass.append (core_L A).window.toPassage _ _ _)

theorem pairArg₂ {R : X → Obj A → Prop} (a : Term Γ f) (b : Term Γ g) (c : Term Γ k)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => R (π z) (y z))) :
    Def Γ (fun x => R x (pair (f x) (pair (g x) (k x)))) :=
  pairArg (R := fun x r => R x (pair (f x) r)) b c (fun π m _ t =>
    pairArg (R := fun y r => R (π y) r) (a.comp m) t (fun _ n => d _ (m.trans n)))

theorem pairArg₃ {R : X → Obj A → Prop} (a : Term Γ f) (b : Term Γ g) (c : Term Γ k)
    (e : Term Γ l)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => R (π z) (y z))) :
    Def Γ (fun x => R x (pair (f x) (pair (g x) (pair (k x) (l x))))) :=
  pairArg₂ (R := fun x r => R x (pair (f x) r)) b c e (fun π m _ t =>
    pairArg (R := fun y r => R (π y) r) (a.comp m) t (fun _ n => d _ (m.trans n)))

theorem row_def (h : Term Γ p) (a : Term Γ f) (b : Term Γ g) (c : Term Γ k)
    (e : Term Γ l) : Def Γ (fun x => Levels.Row (V A) (p x) (f x) (g x) (k x) (l x)) :=
  (pairArg₃ (R := fun x r => mem r (p x)) a b c e
    (fun _ m _ t => Def.mem t (h.comp m))).congr fun _ => row.symm

theorem stage_L (s : Stage i a d t) : L a ∧ L d ∧ L t := by
  obtain ⟨g,b,h,k,v⟩ := placed s.ord
  obtain ⟨d',t',w⟩ := v.2.2.2.2
  obtain ⟨rfl,rfl,rfl⟩ := s.unique ⟨_,_,_,v,w⟩
  exact ⟨k,unpair (unpair (unpair (h.down (row.mp w))).2).2⟩

theorem stage_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) (e : Term Γ l) :
    Def Γ (fun t => Stage (f t) (g t) (k t) (l t)) := by
  have d : Def Γ (fun t => ∃ h, L h ∧ Runs (V A) (f t) h (g t) ∧
      Levels.Row (V A) h (f t) (g t) (k t) (l t)) := by
    refine exL ?_
    intro Y Δ π m h v
    exact (history_def (a.comp m) v (b.comp m)).and
      (row_def v (a.comp m) (b.comp m) (c.comp m) (e.comp m))
  refine d.congr fun t => ⟨fun ⟨h,_,p,q⟩ => ⟨_,_,_,p,q⟩,?_⟩
  intro s
  obtain ⟨h,b,l,_,v⟩ := placed s.ord
  obtain ⟨d,t,w⟩ := v.2.2.2.2
  obtain ⟨rfl,rfl,rfl⟩ := s.unique ⟨_,_,_,v,w⟩
  exact ⟨_,l,v,w⟩

def Answer (a d t f p y : Obj A) :=
  mem y a ∧ ∃ q, mem q d ∧ Val.Append (V A) p y q ∧ Graph.Entry (V A) t f q

theorem answer_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k)
    (d : Term Γ l) (e : Term Γ p) (s : Term Γ q) :
    Def Γ (fun x => Answer (f x) (g x) (k x) (l x) (p x) (q x)) := by
  refine (Def.mem s a).and (exMem b ?_)
  intro Y Δ π m u h
  exact (append_def (e.comp m) (s.comp m) h).and (Def.entry (c.comp m) (d.comp m) h)

theorem defines_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k)
    (d : Term Γ l) (e : Term Γ p) (s : Term Γ q) :
    Def Γ (fun x => Levels.Defines (V A) (tests (V A))
      (f x) (g x) (k x) (l x) (p x) (q x)) := by
  refine Def.ext (S := fun x y => Answer (f x) (g x) (k x) (l x) (p x) y) s
    (fun x _ h => (a.inside x).down h.1) ?_
  intro Y Δ π m u h
  exact answer_def (a.comp m) (b.comp m) (c.comp m) (d.comp m) (e.comp m) h

theorem describes_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) (e : Term Γ l) :
    Def Γ (fun t => Describes (f t) (g t) (k t) (l t)) := by
  have d : Def Γ (fun z => ∃ r, L r ∧ ∃ s, L s ∧ ∃ t, L t ∧ Stage (f z) r s t ∧
      Levels.Defines (V A) (tests (V A)) r s t (g z) (k z) (l z)) := by
    refine exL ?_
    intro Y Δ π m r h
    refine exL ?_
    intro Z Θ ρ n s v
    refine exL ?_
    intro U Ξ σ w t u
    let d := n.trans w
    let q := m.trans d
    exact (stage_def (a.comp q) (h.comp d) (v.comp w) u).and
      (defines_def (h.comp d) (v.comp w) u (b.comp q) (c.comp q) (e.comp q))
  refine d.congr fun _ => ⟨fun ⟨r,_,s,_,t,_,k⟩ => ⟨r,s,t,k⟩,?_⟩
  rintro ⟨r,s,t,h,q⟩
  obtain ⟨a,b,c⟩ := stage_L h
  exact ⟨_,a,_,b,_,c,h,q⟩

theorem describes_L (a : L x) (b : L y) (p : Describes i x y z) : L z := by
  obtain ⟨v,d,t,h,k⟩ := p
  obtain ⟨lv,ld,lt⟩ := stage_L h
  have r : Unary (Answer v d t x y) :=
    fun w => answer_def (.const lv) (.const ld) (.const lt) (.const a) (.const b) w
  obtain ⟨s,m,e⟩ := r.separate lv
  have v : s = z := ext fun u => (e _).trans
    ((and_iff_right_of_imp (fun w => w.1)).trans (k u).symm)
  exact v ▸ m

#print axioms describes_L
#print axioms describes_def

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
