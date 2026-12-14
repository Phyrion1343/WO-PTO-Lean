import OneYTruth.Gap.SetTreeLDescriptions

/-!
# Constructible certificates for the partial set evaluator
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


variable {i j x y z u v d t r c : Obj A} {p q o : X → Obj A}

theorem entries_union (a : L x) (b : L y) :
    ∃ z, L z ∧ ∀ i j, Graph.Entry (V A) z i j ↔
      Graph.Entry (V A) x i j ∨ Graph.Entry (V A) y i j := by
  obtain ⟨z,h,t⟩ := (core_L A).join a b
  refine ⟨z,h,fun i j => ?_⟩
  rw [entry_iff,entry_iff,entry_iff]
  exact t _

theorem exFour {P : X → Obj A → Obj A → Obj A → Obj A → Prop}
    (h : ∀ x i j u v, P x i j u v → L i ∧ L j ∧ L u ∧ L v)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ i j u v : Y → Obj A, Term Δ i → Term Δ j → Term Δ u → Term Δ v →
        Def Δ (fun y => P (π y) (i y) (j y) (u y) (v y))) :
    Def Γ (fun x => ∃ i j u v, P x i j u v) := by
  have p : Def Γ (fun x => ∃ i, L i ∧ ∃ j, L j ∧ ∃ u, L u ∧ ∃ v, L v ∧ P x i j u v) := by
    refine exL ?_
    intro Y Δ π m i a
    refine exL ?_
    intro Z Θ ρ n j b
    refine exL ?_
    intro T Λ τ w x e
    refine exL ?_
    intro S Ξ σ k y l
    let u := w.trans k
    let v := n.trans u
    exact d _ (m.trans v) _ _ _ _ (a.comp v) (b.comp u) (e.comp k) l
  refine p.congr fun z => ⟨fun ⟨i,_,j,_,u,_,v,_,k⟩ => ⟨i,j,u,v,k⟩,?_⟩
  rintro ⟨i,j,u,v,k⟩
  obtain ⟨a,b,c,d⟩ := h _ _ _ _ _ k
  exact ⟨_,a,_,b,_,c,_,d,k⟩

theorem cons_def (g : Term Γ p) (r : Term Γ q) (z : Term Γ l) :
    Def Γ (fun s => ∃ i j x y, q s = cons i j ∧ Graph.Entry (V A) (p s) i x ∧
      Graph.Entry (V A) (p s) j y ∧ Adjoin x y (l s)) := by
  refine exFour ?_ ?_
  · rintro s i j x y ⟨_,a,b,_⟩
    obtain ⟨c,d⟩ := coords (g.inside s) a
    obtain ⟨e,f⟩ := coords (g.inside s) b
    exact ⟨c,e,d,f⟩
  intro Y Δ π m i j x y a b c d
  let α := g.comp m
  exact (pairArg (R := fun s t => q (π s) = pair (tag₁ A) t) a b
    (fun _ n _ t => Def.pair (r.comp (m.trans n)) (Term.const (num_L A _)) t)).and
      ((Def.entry α a c).and ((Def.entry α b d).and (Def.adjoin c d (z.comp m))))

theorem form_def (c : Term Γ f) (g : Term Γ p) (r : Term Γ q) (z : Term Γ l) :
    Def Γ (fun s => ∃ u i j x y, mem u (f s) ∧ q s = form u i j ∧
      Graph.Entry (V A) (p s) i x ∧ Graph.Entry (V A) (p s) j y ∧ Describes u x y (l s)) := by
  have d : Def Γ (fun s => ∃ u, mem u (f s) ∧ ∃ i j x y, q s = form u i j ∧
      Graph.Entry (V A) (p s) i x ∧ Graph.Entry (V A) (p s) j y ∧ Describes u x y (l s)) := by
    refine exMem c ?_
    intro Y Δ π m u h
    refine exFour ?_ ?_
    · rintro s i j x y ⟨_,a,b,_⟩
      obtain ⟨c,d⟩ := coords (g.inside _) a
      obtain ⟨e,f⟩ := coords (g.inside _) b
      exact ⟨c,e,d,f⟩
    intro Z Θ ρ n i j x y a b d e
    let v := m.trans n
    let α := g.comp v
    exact (pairArg₂ (R := fun s t => q (π (ρ s)) = pair (tag₂ A) t) (h.comp n) a b
      (fun _ w _ t => Def.pair (r.comp (v.trans w)) (Term.const (num_L A _)) t)).and
        ((Def.entry α a d).and ((Def.entry α b e).and
          (describes_def (h.comp n) d e (z.comp v))))
  exact d.congr fun _ => by simp only [exists_and_left]

theorem good_def (c : Term Γ f) (g : Term Γ p) :
    Def Γ (fun s => Good (f s) (f s) (p s)) := by
  refine allEntry g ?_
  intro Y Δ π m i z h k
  let α := g.comp m
  let β := c.comp m
  exact ((Def.mem k β).and (Def.pair h (Term.const (num_L A _)) k)).or
    ((cons_def α h k).or (form_def β α h k))

def Inner (c r z : Obj A) := ∃ g, L g ∧ Good c c g ∧ Graph.Entry (V A) g r z

theorem Inner.inside (p : Inner c r z) : L r ∧ L z := by
  obtain ⟨g,l,_,w⟩ := p
  exact coords l w

theorem set_inner_def (c : Obj A) : Relation (Inner c) := by
  intro X Γ i z h k
  refine exObj ?_
  intro Y Δ π m g l
  exact (class_def l.expr).and ((Build.good_def c c l.expr).and
    (l.expr.entry (h.comp m) (k.comp m)))

theorem extend {a : Obj A} (h : L a) (i : L r) (b : L z) (p : Good c c a)
    (q : Action c c a r z) : Inner c r z := by
  obtain ⟨u,t⟩ := adjoin a (pair r z)
  have l (i y) (k : Graph.Entry (V A) a i y) := (adjoin_entry t i y).mpr (.inl k)
  refine ⟨u,h.add (i.pair b) t,fun i y e => ?_,(adjoin_entry t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (adjoin_entry t _ _).mp e with k|⟨rfl,rfl⟩
  · exact (p _ _ k).mono l
  exact q.mono l

theorem merge (p : Inner c i x) (q : Inner c j y) :
    ∃ g, L g ∧ Good c c g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
  obtain ⟨s,a,h,l⟩ := p
  obtain ⟨t,b,k,m⟩ := q
  obtain ⟨u,w,e⟩ := entries_union a b
  refine ⟨u,w,fun i z r => ?_,(e _ _).mpr (.inl l),(e _ _).mpr (.inr m)⟩
  rcases (e _ _).mp r with v|v
  · exact (h _ _ v).mono fun i z l => (e i z).mpr (.inl l)
  exact (k _ _ v).mono fun i z l => (e i z).mpr (.inr l)

theorem realize (a : L c) : ∀ i x, Value c c i x → Inner c i x := by
  let P (i) := ∀ x, Value c c i x → Inner c i x
  have d : Property P := by
    intro X Γ i h
    refine allObj ?_
    intro Y Δ π m x l
    exact (Build.value_def c c (h.comp m) l.expr).imp (set_inner_def _ (h.comp m) l.expr)
  refine Property.strong (P := P) d ?_
  rintro r prev z ⟨g,h,k⟩
  rcases h _ _ k with ⟨m,rfl⟩|⟨i,j,x,y,rfl,w,t,e⟩|⟨u,i,j,x,y,m,rfl,w,t,e⟩
  · have b := a.down m
    exact extend (a := tag₀ A) (num_L _ _) ((num_L _ _).pair b) b
      (fun _ _ k => (zero A _ (entry_iff.mp k)).elim) (.inl ⟨m,rfl⟩)
  · have p := (down_pair (tag₁ A) (pair i j)).2
    have l := prev _ ((down_pair i j).1.trans p) _ ⟨g,h,w⟩
    have n := prev _ ((down_pair i j).2.trans p) _ ⟨g,h,t⟩
    obtain ⟨f,o,b,q,r⟩ := merge l n
    exact extend o ((num_L _ _).pair (l.inside.1.pair n.inside.1))
      (l.inside.2.add n.inside.2 e) b (.inr (.inl ⟨_,_,_,_,rfl,q,r,e⟩))
  have p := (down_pair u (pair i j)).2.trans (down_pair (tag₂ A) _).2
  have l := prev _ ((down_pair i j).1.trans p) _ ⟨g,h,w⟩
  have n := prev _ ((down_pair i j).2.trans p) _ ⟨g,h,t⟩
  obtain ⟨f,o,b,q,r⟩ := merge l n
  exact extend o ((num_L _ _).pair ((a.down m).pair (l.inside.1.pair n.inside.1)))
    (describes_L l.inside.2 n.inside.2 e) b (.inr (.inr ⟨_,_,_,_,_,m,rfl,q,r,e⟩))

theorem value_def (c : Term Γ f) (x : Term Γ p) (y : Term Γ q) :
    Def Γ (fun z => Value (f z) (f z) (p z) (q z)) := by
  have d : Def Γ (fun z => Inner (f z) (p z) (q z)) := by
    refine exL ?_
    intro Y Δ π m g l
    exact (good_def (c.comp m) l).and (Def.entry l (x.comp m) (y.comp m))
  exact d.congr fun z => ⟨fun ⟨_,_,k,v⟩ => ⟨_,k,v⟩,realize (c.inside z) _ _⟩

#print axioms value_def

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
