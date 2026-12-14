import OneYTruth.Gap.SetTreeLValue

/-!
# Definable choice *inside* the constructible class

Ordinal labels and their certificates can be computed in this class.
In particular the least-label construction commutes with restriction
of all quantifiers to it.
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
open Letters Triangle

def Stamped (r z : Obj A) := ∃ g, L g ∧ Bound g ∧ Graph.Entry (V A) g r z

theorem Stamped.inside (p : Stamped r z) : L r ∧ L z := by
  obtain ⟨g,l,_,w⟩ := p
  exact coords l w

theorem stamped_def : Relation (@Stamped _ W D A) := by
  intro X Γ i z h k
  refine exObj ?_
  intro Y Δ π m g l
  refine (class_def l.expr).and (SetTree.Def.and ?_ (l.expr.entry (h.comp m) (k.comp m)))
  refine allObj ?_
  intro Z Θ ρ n r u
  refine allObj ?_
  intro T Λ τ w z v
  let α := l.expr.comp (n.trans w)
  let β := u.expr.comp w
  exact (α.entry β v.expr).imp (Letters.write_def α β v.expr)

theorem append_stamp {a : Obj A} (h : L a) (i : L r) (b : L z) (p : Bound a)
    (q : Write a r z) : Stamped r z := by
  obtain ⟨u,t⟩ := adjoin a (pair r z)
  have l (i y) (k : Graph.Entry (V A) a i y) := (adjoin_entry t i y).mpr (.inl k)
  refine ⟨u,h.add (i.pair b) t,fun i y e => ?_,(adjoin_entry t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (adjoin_entry t _ _).mp e with k|⟨rfl,rfl⟩
  · exact (p _ _ k).mono l
  exact q.mono l

theorem merge_stamp (p : Stamped i x) (q : Stamped j y) :
    ∃ g, L g ∧ Bound g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
  obtain ⟨s,a,h,l⟩ := p
  obtain ⟨t,b,k,m⟩ := q
  obtain ⟨u,w,e⟩ := entries_union a b
  refine ⟨u,w,fun i z r => ?_,(e _ _).mpr (.inl l),(e _ _).mpr (.inr m)⟩
  rcases (e _ _).mp r with v|v
  · exact (h _ _ v).mono fun i z l => (e i z).mpr (.inl l)
  exact (k _ _ v).mono fun i z l => (e i z).mpr (.inr l)

theorem stamp : ∀ x : Obj A, ∀ i, Label i x → Stamped i x := by
  let P (x : Obj A) := ∀ i, Label i x → Stamped i x
  have d : Property P := by
    intro X Γ x h
    refine allObj ?_
    intro Y Δ π m i l
    exact (Letters.label_def l.expr (h.comp m)).imp (stamped_def l.expr (h.comp m))
  refine Property.strong (P := P) d ?_
  rintro z prev r ⟨g,h,k⟩
  rcases h _ _ k with p|⟨i,j,u,x,y,rfl,w,t,a,b⟩
  · exact append_stamp (a := tag₀ A) (num_L _ _) (ord_L p.ord) (ord_L p.1)
      (fun _ _ k => (zero A _ (entry_iff.mp k)).elim) (.inl p)
  have l := prev _ (down_pair x y).1 i ⟨g,h,w⟩
  have n := prev _ (down_pair x y).2 j ⟨g,h,t⟩
  obtain ⟨f,o,d,q,r⟩ := merge_stamp l n
  exact append_stamp o (ord_L b.ord) (l.inside.2.pair n.inside.2) d
    (.inr ⟨_,_,_,_,_,rfl,q,r,a,b⟩)

theorem write_def (h : Term Γ f) (e : Term Γ g) (t : Term Γ k) :
    Def Γ (fun x => Write (f x) (g x) (k x)) := by
  refine (bit_def (num_L _ _) t e).or ?_
  let R := fun x i j u v => k x = pair u v ∧ Graph.Entry (V A) (f x) i u ∧
    Graph.Entry (V A) (f x) j v ∧ ∃ y, L y ∧ Join i j y ∧ Bit (tag₁ A) y (g x)
  have p : Def Γ (fun x => ∃ i j u v, R x i j u v) := by
    refine exFour ?_ ?_
    · rintro x i j u v ⟨_,a,b,_⟩
      obtain ⟨c,d⟩ := coords (h.inside _) a
      obtain ⟨e,f⟩ := coords (h.inside _) b
      exact ⟨c,e,d,f⟩
    intro Y Δ π m i j u v a b c d
    let α := h.comp m
    refine (Def.pair (t.comp m) c d).and ((Def.entry α a c).and
      ((Def.entry α b d).and (exL ?_)))
    intro Z Θ ρ n y l
    exact (join_def (a.comp n) (b.comp n) l).and (bit_def (num_L _ _) l (e.comp (m.trans n)))
  refine p.congr fun _ => ⟨?_,?_⟩
  · rintro ⟨i,j,u,v,r,a,b,y,_,d⟩
    exact ⟨_,_,_,_,_,r,a,b,d⟩
  rintro ⟨i,j,y,u,v,r,a,b,c,d⟩
  exact ⟨_,_,_,_,r,a,b,_,ord_L c.ord,c,d⟩

theorem label_def : Binary (@Label _ W D A) := by
  intro X Γ i x a b
  have d : Def Γ (fun t => Stamped (i t) (x t)) := by
    refine exL ?_
    intro Y Δ π m g v
    refine Def.and (allEntry v ?_) (Def.entry v (a.comp m) (b.comp m))
    intro Z Θ ρ n y z h k
    exact write_def (v.comp n) h k
  exact d.congr fun _ => ⟨fun ⟨_,_,k,v⟩ => ⟨_,k,v⟩,stamp _ _⟩

theorem read_def : Binary (@Read _ W D A) := by
  intro X Γ r x a b
  have d : Def Γ (fun z => ∃ c, L c ∧ ∃ i, L i ∧ ∃ t, L t ∧
      Ord c ∧ Value c c i (x z) ∧ Label t i ∧ Join c t (r z)) := by
    refine exL ?_
    intro Y Δ π m c h
    refine exL ?_
    intro Z Θ ρ n i k
    refine exL ?_
    intro T Λ τ u z t
    let d := n.trans u
    let v := m.trans d
    let α := h.comp d
    let β := k.comp u
    exact (Def.ordinal α).and ((value_def α β (b.comp v)).and
      ((label_def t β).and (join_def α t (a.comp v))))
  refine d.congr fun _ => ⟨fun ⟨c,_,i,_,t,_,l⟩ => ⟨c,i,t,l⟩,?_⟩
  rintro ⟨c,i,t,o,m,n,k⟩
  obtain ⟨a,b⟩ := (stamp _ _ n).inside
  exact ⟨_,ord_L o,_,b,_,a,o,m,n,k⟩

theorem select_def {R : X → Obj A → Prop} (s : Term Γ p)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ {y : Y → Obj A}, Term Δ y → Def Δ (fun t => R (π t) (y t))) :
    Def Γ (fun z => Select (R z) (p z)) := by
  have e : Def Γ (fun z => R z (p z) ∧ ∃ i, L i ∧ Read i (p z) ∧ ∀ j, mem j i →
      ∀ y, L y → Read j y → ¬R z y) := by
    refine (d id (fun {_} h => h) s).and (exL ?_)
    intro Y Δ π m i h
    refine (read_def h (s.comp m)).and (allMem h ?_)
    intro Z Θ ρ n j k
    refine allL ?_
    intro T Λ τ u y l
    exact (read_def (k.comp u) l).imp (d _ (m.trans (n.trans u)) l).neg
  refine e.congr fun z => ⟨?_,?_⟩
  · rintro ⟨v,i,_,m,q⟩
    exact ⟨s.inside _,v,i,m,fun j a y t l => q j a y l t⟩
  rintro ⟨_,v,i,m,q⟩
  exact ⟨v,i,ord_L m.ord,m,fun j a y l t => q j a y t l⟩

theorem select {R : Obj A → Prop} (d : Unary R) (e : ∃ x, L x ∧ R x) :
    ∃ x, Select R x := by
  obtain ⟨x,s,v⟩ := e
  obtain ⟨y,l,⟨_,t⟩,i,h,k⟩ := Letters.select (P := fun x => L x ∧ R x) d.pull
    ⟨x,s,s,v⟩
  exact ⟨y,l,t,i,h,fun j m y a b p => k j m y a b ⟨b,p⟩⟩

#print axioms select_def
#print axioms select

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
