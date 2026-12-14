import OneYTruth.Gap.SetTreeTriangle

/-!
# Ordinal labels for binary descriptions

Letters are ordinals and the only constructor is ordered pairing.
The partial decoding relation may have multiple certificates. Agreement
of the decoded objects follows by internal induction on a decoded tree.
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

namespace Letters
open Triangle

variable {x y r : Obj A}

def Write (g r z : Obj A) :=
  Bit (tag₀ A) z r ∨ ∃ i j k x y, z = pair x y ∧
    Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y ∧
    Join i j k ∧ Bit (tag₁ A) k r

def Bound (g : Obj A) := ∀ r z, Graph.Entry (V A) g r z → Write g r z

def Label (r z : Obj A) := ∃ g, Bound g ∧ Graph.Entry (V A) g r z
def Word (z : Obj A) := ∃ r, Label r z

theorem Write.mono {h : Obj A}
    (w : ∀ i z, Graph.Entry (V A) g i z → Graph.Entry (V A) h i z)
    (t : Write g r z) : Write h r z := by
  rcases t with t|⟨i,j,k,x,y,e,l,u,v,d⟩
  · exact .inl t
  exact .inr ⟨_,_,_,_,_,e,w _ _ l,w _ _ u,v,d⟩

theorem extend (p : Bound g) (q : Write g r z) : Label r z := by
  obtain ⟨u,t⟩ := adjoin g (pair r z)
  have h (i y) (k : Graph.Entry (V A) g i y) :=
    (adjoin_entry t i y).mpr (.inl k)
  refine ⟨u,fun i y e => ?_,(adjoin_entry t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (adjoin_entry t _ _).mp e with l|⟨rfl,rfl⟩
  · exact (p _ _ l).mono h
  exact q.mono h

theorem merge (p : Label i x) (q : Label j y) :
    ∃ g, Bound g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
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


theorem Label.ord (q : Label i x) : Ord i := by
  obtain ⟨g,l,m⟩ := q
  rcases l _ _ m with h|⟨_,_,_,_,_,_,_,_,_,h⟩ <;> exact h.ord

theorem letter (h : Ord x) : Word x := by
  have p : Bound (tag₀ A) := fun _ _ k => (zero A _ (entry_iff.mp k)).elim
  obtain ⟨_,e⟩ := bit h (.inl rfl)
  exact ⟨_,extend p (.inl e)⟩

theorem numeral (A : Arithmetic W D) (n : N) : Word (num A n) :=
  letter (member_ord (omega_ord _) ((numbers _ _).mpr ⟨_,rfl⟩))

theorem Word.pair (p : Word x) (q : Word y) : Word (SetTree.pair x y) := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨k,h⟩ := Triangle.join p.ord q.ord
  obtain ⟨_,s⟩ := bit h.ord (.inr rfl)
  obtain ⟨g,l,u,v⟩ := merge p q
  exact ⟨_,extend l (.inr ⟨_,_,_,_,_,rfl,u,v,h,s⟩)⟩

theorem write_def (a : Expr Γ p) (b : Expr Γ q) (c : Expr Γ l) :
    Def A Γ (fun z => Write (p z) (q z) (l z)) := by
  refine (bit_def _ c b).or (exObj ?_)
  intro Y Δ π m i h
  refine exObj ?_
  intro Z Θ ρ n j u
  refine exObj ?_
  intro T Λ τ w k v
  refine exObj ?_
  intro S Ξ σ e x d
  refine exObj ?_
  intro R Φ ψ f y t
  let r₀ := e.trans f
  let r₁ := w.trans r₀
  let r₂ := n.trans r₁
  let r₃ := m.trans r₂
  let ν := h.expr.comp r₂
  let α := u.expr.comp r₁
  let β := v.expr.comp r₀
  let γ := d.expr.comp f
  let δ := a.comp r₃
  exact ((c.comp r₃).eq (γ.pair t.expr)).and
    ((δ.entry ν γ).and ((δ.entry α t.expr).and
      ((join_def ν α β).and (bit_def _ β (b.comp r₃)))))

theorem label_def (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun z => Label (p z) (q z)) := by
  refine exObj ?_
  intro Y Δ π m g h
  refine Def.and ?_ (h.expr.entry (a.comp m) (b.comp m))
  refine allObj ?_
  intro Z Θ ρ n r u
  refine allObj ?_
  intro T Λ τ w z v
  let α := h.expr.comp (n.trans w)
  let β := u.expr.comp w
  exact (α.entry β v.expr).imp (write_def α β v.expr)

theorem word_def : Property (@Word _ W D A) := by
  intro X Γ z h
  refine exObj ?_
  intro Y Δ π m i k
  exact label_def k.expr (h.comp m)

theorem agree : ∀ x : Obj A, ∀ r y, Label r x → Label r y → x = y := by
  let P (x : Obj A) := ∀ r y, Label r x → Label r y → x = y
  have d : Property P := by
    intro X Γ x h
    refine allObj ?_
    intro Y Δ π m r k
    refine allObj ?_
    intro Z Θ ρ n y l
    let α := h.comp (m.trans n)
    let β := k.expr.comp n
    exact (label_def β α).imp ((label_def β l.expr).imp (α.eq l.expr))
  refine Property.strong (P := P) d ?_
  rintro z prev r y ⟨g,k,u⟩ ⟨f,l,v⟩
  rcases k _ _ u with p|⟨i,j,w,x,x',rfl,h,d,a,b⟩ <;>
    rcases l _ _ v with q|⟨m,n,w',y,y',rfl,h',d',a',b'⟩
  · exact (p.injective q).2
  · exact (tag₀₁ _ (p.injective b').1).elim
  · exact (tag₀₁ _ (q.injective b).1).elim
  obtain ⟨_,rfl⟩ := b.injective b'
  obtain ⟨rfl,rfl⟩ := a.injective a'
  exact congrArg₂ pair
    (prev _ (down_pair x x').1 _ _ ⟨g,k,h⟩ ⟨f,l,h'⟩)
    (prev _ (down_pair x x').2 _ _ ⟨g,k,d⟩ ⟨f,l,d'⟩)

theorem code_word (o : Ord c) : ∀ i, ∀ x, Value c c i x → Word i := by
  let P (i : Obj A) := ∀ x, Value c c i x → Word i
  have d : Property P := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x h
    exact (value_def c c (k.comp m) h.expr).imp (word_def (k.comp m))
  refine Property.strong (P := P) d ?_
  rintro i h x ⟨g,p,k⟩
  rcases p _ _ k with ⟨m,rfl⟩|⟨i,j,x,y,rfl,u,v,_⟩|⟨o',i,j,x,y,m,rfl,u,v,_⟩
  · exact (numeral _ _).pair (letter (member_ord o m))
  · have a := (down_pair (tag₁ A) (pair i j)).2
    exact (numeral _ _).pair ((h i ((down_pair i j).1.trans a) x ⟨g,p,u⟩).pair
      (h j ((down_pair i j).2.trans a) y ⟨g,p,v⟩))
  have a := (down_pair o' (pair i j)).2.trans (down_pair (tag₂ A) _).2
  exact (numeral _ _).pair ((letter (member_ord o m)).pair
    ((h i ((down_pair i j).1.trans a) x ⟨g,p,u⟩).pair
      (h j ((down_pair i j).2.trans a) y ⟨g,p,v⟩)))

#print axioms agree
#print axioms code_word

end Letters

end Build

end OmegaY.PTO.Gap.SetTree
