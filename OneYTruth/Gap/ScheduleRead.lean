import OneYTruth.Gap.NameSchedule

/-! Bounded access to each of the three scheduled rows. Row two
takes the larger of two addresses by an explicit case distinction. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function NameCode BoundedDef
open OldDef (Base Obj Number At)
attribute [local instance] indexOrder
variable {k : ℕ} {B : Base} {X : Type} {Γ : Set (X → B.U)}
    {s t : X → Sym k B} {n d : X → Number B} {f g a : X → Obj B}
    {R : History k B}

theorem syntaxKey_read (l : Term Γ (fun x => (n x).val))
    (p : Term Γ (fun x => (f x).val)) (q : Term Γ (fun x => (g x).val))
    (r : Term Γ (fun x => (a x).val)) :
    Def B.V Γ (fun x => syntaxKey B (n x) (f x) (g x) = a x) := by
  let Y := fun A => Number A × Obj A × Obj A × Obj A
  let Δ := scope (X:=Y) B Γ (fun x => (n x,f x,g x,a x))
  have u : OldDef.Term Δ (fun A z => pos A.H z.1) := l
  have v : OldDef.Term Δ (fun _ z => z.2.1) := p
  have w : OldDef.Term Δ (fun _ z => z.2.2.1) := q
  have b : OldDef.Term Δ (fun _ z => z.2.2.2) := r
  exact applyAt ((pair_graph u.graph (pair_graph v.graph w.graph)).eq b.graph)

theorem childKey_read (l : Input B.H Γ (fun x => (s x).1))
    (p : Term Γ (fun x => (s x).2.val)) (q : Term Γ (fun x => (g x).val))
    (r : Term Γ (fun x => (a x).val)) :
    Def B.V Γ (fun x => childKey (s x) (g x) = a x) := by
  let Y := fun A => Sym k A × Obj A × Obj A
  let Δ := scope (X:=Y) B Γ (fun x => (s x,g x,a x))
  have u : Letter Δ (fun _ z => z.1) := ⟨⟨l.first,l.rest⟩,p⟩
  have w : OldDef.Term Δ (fun _ z => z.2.1) := q
  have b : OldDef.Term Δ (fun _ z => z.2.2) := r
  exact applyAt ((pair_graph u.graph w.graph).eq b.graph)

theorem eqKey_read (l : Input B.H Γ (fun x => (s x).1))
    (p : Term Γ (fun x => (s x).2.val)) (u : Input B.H Γ (fun x => (t x).1))
    (q : Term Γ (fun x => (t x).2.val)) (r : Term Γ (fun x => (a x).val)) :
    Def B.V Γ (fun x => eqKey (s x) (t x) = a x) := by
  let Y := fun A => Sym k A × Sym k A × Obj A
  let Δ := scope (X:=Y) B Γ (fun x => (s x,t x,a x))
  have v : Letter Δ (fun _ z => z.1) := ⟨⟨l.first,l.rest⟩,p⟩
  have w : Letter Δ (fun _ z => z.2.1) := ⟨⟨u.first,u.rest⟩,q⟩
  have b : OldDef.Term Δ (fun _ z => z.2.2) := r
  exact applyAt ((pair_graph v.graph w.graph).eq b.graph)

variable (h : ReadsPhase B.H (X:=Unit) ∅ (fun _ => R))
include h

theorem lookup {i : X → Ix k B} (r : Number B) (l : Input B.H Γ i)
    (p : Term Γ (fun x => (d x).val)) (q : Term Γ (fun x => (a x).val)) :
    Def B.V Γ (fun x => R (time (i x) r (d x)) (a x)) :=
  h (Δ:=Γ) (fun _ : X => ()) (fun _ b => False.elim b)
    (i:=fun x => time (i x) r (d x)) (z:=a) ⟨l.first,l.rest,Term.const r.val,p⟩ q

theorem value_read (i : Ix k B) (l : Term Γ (fun x => (n x).val))
    (p : Term Γ (fun x => (d x).val)) (v : Term Γ (fun x => (f x).val))
    (w : Term Γ (fun x => (g x).val)) :
    Def B.V Γ (fun x => value R i (n x) (d x) (f x) (g x)) := by
  have t : Def B.V Γ (fun x => ∃ a, syntaxKey B (n x) (f x) (g x) = a ∧
      R (time i (zNum B.H) (d x)) a) := by
    refine HullTriangle.exOld B.H ?_
    intro Y Δ π m u z
    exact (syntaxKey_read (n:=n ∘ π) (f:=f ∘ π) (g:=g ∘ π)
      (m.term l) (m.term v) (m.term w) z).and
      (lookup h (d:=d ∘ π) _ (Input.const i) (m.term p) z)
  exact t.congr fun _ => by simp [value]

theorem sat_read (i : Ix k B) : SatRead B.H i (value R i) := by
  intro X Γ n f g a b c
  exact (value_read h (n:=fun x : X × Number B => n x.1)
    (d:=Prod.snd) (f:=fun x => f x.1) (g:=fun x => g x.1) i (a.fst _)
    (Term.snd _ _) (b.fst _) (c.fst _)).ex (BoundedDef.numbers B.H)

theorem child_read (s t : X → Symbol B.H k) (l : Input B.H Γ (fun x => (s x).1))
    (p : Term Γ (fun x => (s x).2.val)) (u : Input B.H Γ (fun x => (t x).1))
    (q : Term Γ (fun x => (t x).2.val)) :
    Def B.V Γ (fun x => child R (s x) (t x)) := by
  have b : Def B.V Γ (fun x => ∃ a, childKey (s x) (t x).2 = a ∧
      R (time (t x).1 (one B) (zNum B.H)) a) := by
    refine HullTriangle.exOld B.H ?_
    intro Y Δ π m v z
    have j := fun f e => m.term (.inl e : Term Γ f)
    exact (childKey_read (s:=s ∘ π) (g:=fun x => (t (π x)).2)
      (l.comp π j) (m.term p) (m.term q) z).and
        (lookup h (d:=fun _ => zNum B.H) _ (u.comp π j) (Term.const _) z)
  exact b.congr fun _ => by simp [child]

theorem same_key (s t : X → Symbol B.H k) (l : Input B.H Γ (fun x => (s x).1))
    (p : Term Γ (fun x => (s x).2.val)) (u : Input B.H Γ (fun x => (t x).1))
    (q : Term Γ (fun x => (t x).2.val)) {i : X → Ix k B} (a : Input B.H Γ i) :
    Def B.V Γ (fun x => R (time (i x) (two B) (zNum B.H)) (eqKey (s x) (t x))) := by
  have b : Def B.V Γ (fun x => ∃ v, eqKey (s x) (t x) = v ∧
      R (time (i x) (two B) (zNum B.H)) v) := by
    refine HullTriangle.exOld B.H ?_
    intro Y Δ π m v z
    have j := fun f e => m.term (.inl e : Term Γ f)
    exact (eqKey_read (s:=s ∘ π) (t:=t ∘ π) (l.comp π j) (m.term p)
      (u.comp π j) (m.term q) z).and
        (lookup h (d:=fun _ => zNum B.H) _ (a.comp π j) (Term.const _) z)
  exact b.congr fun _ => by simp

theorem same_read (s t : X → Symbol B.H k) (l : Input B.H Γ (fun x => (s x).1))
    (p : Term Γ (fun x => (s x).2.val)) (u : Input B.H Γ (fun x => (t x).1))
    (q : Term Γ (fun x => (t x).2.val)) :
    Def B.V Γ (fun x => same R (s x) (t x)) := by
  have z := lt_ambient l u
  refine ((z.and (same_key h s t l p u q u)).or
    (z.neg.and (same_key h s t l p u q l))).congr fun x => ?_
  by_cases e : (s x).1 < (t x).1
  · simp only [same,max_eq_right e.le,e,true_and,not_true_eq_false,false_and,or_false]
  simp only [same,max_eq_left (le_of_not_gt e),e,false_and,not_false_eq_true,true_and,false_or]

#print axioms sat_read
#print axioms child_read
#print axioms same_read
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
