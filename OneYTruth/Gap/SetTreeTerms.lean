import OneYTruth.Gap.SetTreeSkolem

/-!
# The Skolem hull as an internally countably indexed class

The terms have one binary constructor and one request constructor.
A bounded set of term codes suffices, although no collecting axiom
has been assumed for their values.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Skolem

variable {R : Obj A → Obj A → Prop} {x y r : Obj A}

noncomputable def call (i : Obj A) := pair (tag₂ A) i

def Action (b : Obj A) (R : Obj A → Obj A → Prop) (g r z : Obj A) :=
  (mem z b ∧ r = lit z) ∨
  (∃ i j x y, r = cons i j ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y ∧
    z = pair x y) ∨
  (∃ i x, r = call i ∧ Graph.Entry (V A) g i x ∧ Letters.Select (R x) z)

def Good (b : Obj A) (R : Obj A → Obj A → Prop) (g : Obj A) :=
  ∀ r z, Graph.Entry (V A) g r z → Action b R g r z

def Value (b : Obj A) (R : Obj A → Obj A → Prop) (r z : Obj A) :=
  ∃ g, Good b R g ∧ Graph.Entry (V A) g r z

def Coded (b : Obj A) (R : Obj A → Obj A → Prop) (z : Obj A) := ∃ r, Value b R r z

theorem Action.mono {h : Obj A}
    (w : ∀ i z, Graph.Entry (V A) g i z → Graph.Entry (V A) h i z)
    (t : Action b R g r z) : Action b R h r z := by
  rcases t with t|⟨i,j,x,y,e,l,k,d⟩|⟨i,x,e,l,d⟩
  · exact .inl t
  · exact .inr (.inl ⟨i,j,x,y,e,w _ _ l,w _ _ k,d⟩)
  exact .inr (.inr ⟨i,x,e,w _ _ l,d⟩)

theorem extend (p : Good b R g) (q : Action b R g r z) : Value b R r z := by
  obtain ⟨u,t⟩ := adjoin g (pair r z)
  have h (i y) (k : Graph.Entry (V A) g i y) :=
    (adjoin_entry t i y).mpr (.inl k)
  refine ⟨u,fun i y e => ?_,(adjoin_entry t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (adjoin_entry t _ _).mp e with l|⟨rfl,rfl⟩
  · exact (p _ _ l).mono h
  exact q.mono h

theorem merge (p : Value b R i x) (q : Value b R j y) :
    ∃ g, Good b R g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
  obtain ⟨s,a,l⟩ := p
  obtain ⟨t,k,m⟩ := q
  obtain ⟨u,h⟩ := union (double s t)
  have e (v z) : Graph.Entry (V A) u v z ↔ Graph.Entry (V A) s v z ∨ Graph.Entry (V A) t v z := by
    rw [entry_iff,h,entry_iff,entry_iff]
    simp only [mem_double]
    exact ⟨fun ⟨r,h,e₀⟩ => by
      rcases h with rfl|rfl
      · exact .inl e₀
      exact .inr e₀,fun t => t.elim (fun m => ⟨_,.inl rfl,m⟩) (fun m => ⟨_,.inr rfl,m⟩)⟩
  refine ⟨u,fun i z r => ?_,(e _ _).mpr (.inl l),(e _ _).mpr (.inr m)⟩
  rcases (e _ _).mp r with v|v
  · exact (a _ _ v).mono fun i z l => (e i z).mpr (.inl l)
  exact (k _ _ v).mono fun i z l => (e i z).mpr (.inr l)

theorem literal (l : mem x b) : Coded b R x := by
  have p : Good b R (tag₀ A) := fun _ _ k => (zero A _ (entry_iff.mp k)).elim
  exact ⟨_,extend p (.inl ⟨l,rfl⟩)⟩


theorem Coded.pair (p : Coded b R x) (q : Coded b R y) :
    Coded b R (SetTree.pair x y) := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨g,l,a,k⟩ := merge p q
  exact ⟨_,extend l (.inr (.inl ⟨i,j,x,y,rfl,a,k,rfl⟩))⟩

theorem replies (b : Obj A) (d : Relation R) : Replies (Coded b R) R := by
  rintro x ⟨i,g,k,u⟩ l
  obtain ⟨y,v⟩ := Letters.select (P := R x) (fun h => d (Expr.const _ _) h) l
  exact ⟨_,⟨_,extend k (.inr (.inr ⟨i,x,rfl,u,v⟩))⟩,v.2.1⟩

theorem cons_def (g : Expr Γ p) (r : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun s => ∃ i j x y, q s = cons i j ∧ Graph.Entry (V A) (p s) i x ∧
      Graph.Entry (V A) (p s) j y ∧ l s = pair x y) := by
  refine exObj ?_
  intro Y Δ π m i a
  refine exObj ?_
  intro Z Θ ρ n j b
  refine exObj ?_
  intro T Λ τ w x e
  refine exObj ?_
  intro S Ξ σ k y d
  let u := w.trans k
  let v := n.trans u
  let c := m.trans v
  let α := a.expr.comp v
  let β := b.expr.comp u
  let γ := g.comp c
  exact ((r.comp c).eq ((Expr.const _ (tag₁ A)).pair (α.pair β))).and
    ((γ.entry α (e.expr.comp k)).and ((γ.entry β d.expr).and
      ((z.comp c).eq ((e.expr.comp k).pair d.expr))))

theorem call_def (d : Relation R) (g : Expr Γ p) (r : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun s => ∃ i x, q s = call i ∧ Graph.Entry (V A) (p s) i x ∧
      Letters.Select (R x) (l s)) := by
  refine exObj ?_
  intro Y Δ π m i a
  refine exObj ?_
  intro Z Θ ρ n x h
  let t := m.trans n
  let u := a.expr.comp n
  exact ((r.comp t).eq ((Expr.const _ (tag₂ A)).pair u)).and
    (((g.comp t).entry u h.expr).and
      (Letters.select_def (R := fun z => R (elem (x z))) (z.comp t)
        (fun {_ _} _ s {_} v => d (h.expr.comp s) v)))

theorem good_def (b : Obj A) (d : Relation R) (g : Expr Γ p) :
    Def A Γ (fun x => Good b R (p x)) := by
  refine allObj ?_
  intro Y Δ π m i h
  refine allObj ?_
  intro Z Θ ρ n z k
  let α := g.comp (m.trans n)
  let β := h.expr.comp n
  exact (α.entry β k.expr).imp
    (((k.expr.mem (Expr.const _ b)).and (β.eq ((Expr.const _ (tag₀ A)).pair k.expr))).or
      ((cons_def α β k.expr).or (call_def d α β k.expr)))

theorem value_def (b : Obj A) (d : Relation R) : Relation (Value b R) := by
  intro X Γ i z x y
  refine exObj ?_
  intro Y Δ π m g l
  exact (good_def b d l.expr).and (l.expr.entry (x.comp m) (y.comp m))

theorem coded_def (b : Obj A) (d : Relation R) : Property (Coded b R) := by
  intro X Γ z x
  refine exObj ?_
  intro Y Δ π m i k
  exact value_def b d k.expr (x.comp m)

theorem unique (b : Obj A) (d : Relation R) :
    ∀ i x y, Value b R i x → Value b R i y → x = y := by
  let P (i : Obj A) := ∀ x y, Value b R i x → Value b R i y → x = y
  have p : Property P := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x l
    refine allObj ?_
    intro Z Θ ρ n y h
    let α := k.comp (m.trans n)
    exact (value_def b d α (l.expr.comp n)).imp
      ((value_def b d α h.expr).imp ((l.expr.comp n).eq h.expr))
  refine Property.strong (P := P) p ?_
  rintro r h x y ⟨g,l,a⟩ ⟨k,m,s⟩
  have eq {i z w} (u : Below i r) (v : Graph.Entry (V A) g i z)
      (t : Graph.Entry (V A) k i w) : z = w :=
    h i u _ _ ⟨g,l,v⟩ ⟨k,m,t⟩
  have p := l _ _ a
  have q := m _ _ s
  rcases p with ⟨_,rfl⟩|⟨i,j,u,v,rfl,w,t,e⟩|⟨i,u,rfl,w,e⟩
  · rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨_,_,a,_⟩
    · exact (pair_split a).2
    · exact (tag₀₁ _ (pair_split a).1).elim
    exact (tag₀₂ _ (pair_split a).1).elim
  · rcases q with ⟨_,a⟩|⟨i',j',u',v',a,w',t',e'⟩|⟨_,_,a,_⟩
    · exact (tag₀₁ _ (pair_split a).1.symm).elim
    · obtain ⟨rfl,rfl⟩ := pair_split (pair_split a).2
      have r := (down_pair (tag₁ A) (pair i j)).2
      obtain rfl := eq ((down_pair i j).1.trans r) w w'
      obtain rfl := eq ((down_pair i j).2.trans r) t t'
      exact e.trans e'.symm
    exact (tag₁₂ _ (pair_split a).1).elim
  rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨i',u',a,w',e'⟩
  · exact (tag₀₂ _ (pair_split a).1.symm).elim
  · exact (tag₁₂ _ (pair_split a).1.symm).elim
  obtain rfl := (pair_split a).2
  obtain rfl := eq (down_pair (tag₂ A) i).2 w w'
  exact e.single e'

theorem bound (d : Relation R) (c : Obj A) (c₀ : Closed c)
    (t : mem b c) (m : mem (omega A) c) (u : ∀ x, mem x b → L x) :
    ∀ i x, Value b R i x → mem i c ∧ L x := by
  let P (i : Obj A) := ∀ x, Value b R i x → mem i c ∧ L x
  have e : Property P := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x l
    exact (value_def b d (k.comp m) l.expr).imp
      (((k.comp m).mem (Expr.const _ c)).and (class_def l.expr))
  have n (i : N) := c₀.trans _ m _ ((numbers _ _).mpr ⟨i,rfl⟩)
  refine Property.strong (P := P) e ?_
  rintro r h x ⟨g,l,a⟩
  rcases l _ _ a with ⟨k,rfl⟩|⟨i,j,u,v,rfl,w,t,e⟩|⟨i,u,rfl,w,e⟩
  · exact ⟨c₀.pair (n _) (c₀.trans _ t _ k),u _ k⟩
  · have a := (down_pair (tag₁ A) (pair i j)).2
    obtain ⟨l₁,u₁⟩ := h _ ((down_pair i j).1.trans a) _ ⟨g,l,w⟩
    obtain ⟨l₂,u₂⟩ := h _ ((down_pair i j).2.trans a) _ ⟨g,l,t⟩
    exact ⟨c₀.pair (n _) (c₀.pair l₁ l₂),e.symm ▸ u₁.pair u₂⟩
  exact ⟨c₀.pair (n _) (h _ (down_pair (tag₂ A) i).2 _ ⟨g,l,w⟩).1,e.1⟩

#print axioms unique
#print axioms bound
end Skolem

end Build

end OmegaY.PTO.Gap.SetTree
