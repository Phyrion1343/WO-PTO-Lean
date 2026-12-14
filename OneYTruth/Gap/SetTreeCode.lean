import OneYTruth.Gap.SetTreeRows

/-!
# Descriptions below an ordinal cut

The constants belong to one fixed transitive support containing the
cut and omega. The other operations are adjunction and taking the
extension of a definition over any certified earlier level. No choice
of a truth table or a history for each earlier ordinal is made.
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

variable {r x y : Obj A}

def Describes (i f p z : Obj A) :=
  ∃ a d t, Stage i a d t ∧ Levels.Defines (V A) (tests (V A)) a d t f p z

theorem describes_def (i : Expr Γ p) (f : Expr Γ q) (u : Expr Γ l) (z : Expr Γ o) :
    Def A Γ (fun x => Describes (p x) (q x) (l x) (o x)) := by
  refine exObj ?_
  intro Y Δ π m a h
  refine exObj ?_
  intro Z Θ ρ n d k
  refine exObj ?_
  intro T Λ τ w t b
  let v := n.trans w
  let j := m.trans v
  let α := h.expr.comp v
  let δ := k.expr.comp w
  refine (stage_def (i.comp j) α δ b.expr).and (allObj ?_)
  intro S Ξ σ s y r
  refine (r.expr.mem (z.comp (j.trans s))).iff
    ((r.expr.mem (α.comp s)).and (exObj ?_))
  intro B Φ ψ e q' c
  let a₁ := s.trans e
  let a₂ := j.trans a₁
  exact (c.expr.mem (δ.comp a₁)).and
    ((val_append (u.comp a₂) (r.expr.comp e) c.expr).and
      ((b.expr.comp a₁).entry (f.comp a₂) c.expr))

theorem Describes.unique (u : Describes i f v x) (l : Describes i f v y) : x = y := by
  obtain ⟨_,_,_,s,h⟩ := u
  obtain ⟨_,_,_,r,q⟩ := l
  obtain ⟨rfl,rfl,rfl⟩ := s.unique r
  exact ext fun z => (h z).trans (q z).symm

noncomputable def tag₀ (A : Arithmetic W D) := num A A.raw.zero
noncomputable def tag₁ (A : Arithmetic W D) := num A (A.raw.S A.raw.zero)
noncomputable def tag₂ (A : Arithmetic W D) := num A (A.raw.S (A.raw.S A.raw.zero))
noncomputable def lit (x : Obj A) := pair (tag₀ A) x
noncomputable def cons (i j : Obj A) := pair (tag₁ A) (pair i j)
noncomputable def form (u i j : Obj A) := pair (tag₂ A) (pair u (pair i j))

def Action (b c g r z : Obj A) :=
  (mem z b ∧ r = lit z) ∨
  (∃ i j x y, r = cons i j ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y ∧
    Adjoin x y z) ∨
  (∃ u i j x y, mem u c ∧ r = form u i j ∧ Graph.Entry (V A) g i x ∧
    Graph.Entry (V A) g j y ∧ Describes u x y z)

def Good (b c g : Obj A) :=
  ∀ r z, Graph.Entry (V A) g r z → Action b c g r z

def Value (b c r z : Obj A) :=
  ∃ g, Good b c g ∧ Graph.Entry (V A) g r z

def Coded (b c z : Obj A) := ∃ r, Value b c r z

theorem Action.mono {h : Obj A}
    (w : ∀ i z, Graph.Entry (V A) g i z → Graph.Entry (V A) h i z)
    (t : Action b c g r z) : Action b c h r z := by
  rcases t with t|⟨i,j,x,y,e,l,k,d⟩|⟨u,i,j,x,y,m,e,l,k,d⟩
  · exact .inl t
  · exact .inr (.inl ⟨i,j,x,y,e,w _ _ l,w _ _ k,d⟩)
  exact .inr (.inr ⟨u,i,j,x,y,m,e,w _ _ l,w _ _ k,d⟩)

theorem extend (p : Good b c g) (q : Action b c g r z) : Value b c r z := by
  obtain ⟨u,t⟩ := adjoin g (pair r z)
  have h (i y) (k : Graph.Entry (V A) g i y) :=
    (adjoin_entry t i y).mpr (.inl k)
  refine ⟨u,fun i y e => ?_,(adjoin_entry t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (adjoin_entry t _ _).mp e with l|⟨rfl,rfl⟩
  · exact (p _ _ l).mono h
  exact q.mono h

theorem merge (p : Value b c i x) (q : Value b c j y) :
    ∃ g, Good b c g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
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

theorem literal (l : mem x b) : Coded b c x := by
  have p : Good b c (tag₀ A) := fun _ _ k => (zero A _ (entry_iff.mp k)).elim
  exact ⟨_,extend p (.inl ⟨l,rfl⟩)⟩

theorem Coded.add (p : Coded b c x) (q : Coded b c y) (h : Adjoin x y z) :
    Coded b c z := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨g,l,a,k⟩ := merge p q
  exact ⟨_,extend l (.inr (.inl ⟨i,j,x,y,rfl,a,k,h⟩))⟩

theorem Coded.defined (p : Coded b c x) (q : Coded b c y)
    (m : mem u c) (h : Describes u x y z) : Coded b c z := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨g,l,a,k⟩ := merge p q
  exact ⟨_,extend l (.inr (.inr ⟨u,i,j,x,y,m,rfl,a,k,h⟩))⟩

theorem Coded.double (p : Coded b c x) (q : Coded b c y)
    (e : Coded b c (tag₀ A)) : Coded b c (SetTree.double x y) := by
  obtain ⟨z,l⟩ := adjoin (tag₀ A) x
  refine (e.add p l).add q ?_
  intro t
  rw [mem_double,l]
  exact or_congr (or_iff_right (zero A _)).symm Iff.rfl

theorem Coded.pair (p : Coded b c x) (q : Coded b c y)
    (e : Coded b c (tag₀ A)) : Coded b c (SetTree.pair x y) :=
  (p.double p e).double (p.double q e) e

#print axioms Coded.pair

end Build

end OmegaY.PTO.Gap.SetTree
