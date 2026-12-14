import OneYTruth.Gap.SetTreeCode

/-!
# Decoding constructible descriptions

The code, including its ordinal parameter, is an object of a fixed
set closed under adjunction. The uniqueness induction is on the code.
It applies equally to descriptions using nonstandard formula trees.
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

theorem adjoin_def (x : Expr Γ p) (y : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun t => Adjoin (p t) (q t) (l t)) := by
  refine allObj ?_
  intro Y Δ π m i a
  exact (a.expr.mem (z.comp m)).iff
    ((a.expr.mem (x.comp m)).or (a.expr.eq (y.comp m)))

theorem cons_def (g : Expr Γ p) (r : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun s => ∃ i j x y, q s = cons i j ∧ Graph.Entry (V A) (p s) i x ∧
      Graph.Entry (V A) (p s) j y ∧ Adjoin x y (l s)) := by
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
      (adjoin_def (e.expr.comp k) d.expr (z.comp c))))

theorem form_def (c : Obj A) (g : Expr Γ p) (r : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun s => ∃ u i j x y, mem u c ∧ q s = form u i j ∧
      Graph.Entry (V A) (p s) i x ∧ Graph.Entry (V A) (p s) j y ∧ Describes u x y (l s)) := by
  refine exObj ?_
  intro Y Δ π m u h
  refine exObj ?_
  intro Z Θ ρ n i a
  refine exObj ?_
  intro T Λ τ w j b
  refine exObj ?_
  intro S Ξ σ k x e
  refine exObj ?_
  intro R Φ ψ d y f
  let r₀ := k.trans d
  let r₁ := w.trans r₀
  let r₂ := n.trans r₁
  let r₃ := m.trans r₂
  let ν := h.expr.comp r₂
  let α := a.expr.comp r₁
  let β := b.expr.comp r₀
  let γ := g.comp r₃
  exact (ν.mem (Expr.const _ c)).and
    (((r.comp r₃).eq ((Expr.const _ (tag₂ A)).pair (ν.pair (α.pair β)))).and
      ((γ.entry α (e.expr.comp d)).and ((γ.entry β f.expr).and
        (describes_def ν (e.expr.comp d) f.expr (z.comp r₃)))))

theorem good_def (b c : Obj A) (g : Expr Γ p) :
    Def A Γ (fun x => Good b c (p x)) := by
  refine allObj ?_
  intro Y Δ π m i h
  refine allObj ?_
  intro Z Θ ρ n z k
  let α := g.comp (m.trans n)
  let β := h.expr.comp n
  exact (α.entry β k.expr).imp
    (((k.expr.mem (Expr.const _ b)).and (β.eq ((Expr.const _ (tag₀ A)).pair k.expr))).or
      ((cons_def α β k.expr).or (form_def c α β k.expr)))

theorem value_def (b c : Obj A) (x : Expr Γ p) (y : Expr Γ q) :
    Def A Γ (fun z => Value b c (p z) (q z)) := by
  refine exObj ?_
  intro Y Δ π m g l
  exact (good_def b c l.expr).and (l.expr.entry (x.comp m) (y.comp m))

theorem coded_def (b c : Obj A) (x : Expr Γ p) : Def A Γ (fun y => Coded b c (p y)) := by
  refine exObj ?_
  intro Y Δ π m i k
  exact value_def b c k.expr (x.comp m)

theorem pair_split {a₁ a₂ b₁ b₂ : Obj A} (e : pair a₁ a₂ = pair b₁ b₂) :
    a₁ = b₁ ∧ a₂ = b₂ :=
  (pair_iff.mpr (rfl : pair a₁ a₂ = _)).injective (pair_iff.mpr e)

theorem down_pair (i j : Obj A) : Below i (pair i j) ∧ Below j (pair i j) :=
  pair_down (pair_iff.mpr rfl)

theorem tag₀₁ (A : Arithmetic W D) : tag₀ A ≠ tag₁ A := fun e =>
  A.succ_ne _ (injective A e.symm)
theorem tag₀₂ (A : Arithmetic W D) : tag₀ A ≠ tag₂ A := fun e =>
  A.succ_ne _ (injective A e.symm)
theorem tag₁₂ (A : Arithmetic W D) : tag₁ A ≠ tag₂ A := fun e =>
  A.succ_ne _ (A.succ_inj (injective A e.symm))

def Unique (b c i : Obj A) := ∀ x y, Value b c i x → Value b c i y → x = y

theorem unique (b c : Obj A) : ∀ i, Unique b c i := by
  have d : Property (Unique b c) := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x l
    refine allObj ?_
    intro Z Θ ρ n y h
    let α := k.comp (m.trans n)
    exact (value_def b c α (l.expr.comp n)).imp
      ((value_def b c α h.expr).imp ((l.expr.comp n).eq h.expr))
  refine Property.strong (P := Unique b c) d ?_
  rintro r h x y ⟨g,l,a⟩ ⟨k,m,s⟩
  have eq {i z w} (u : Below i r) (v : Graph.Entry (V A) g i z)
      (t : Graph.Entry (V A) k i w) : z = w :=
    h i u _ _ ⟨g,l,v⟩ ⟨k,m,t⟩
  have p := l _ _ a
  have q := m _ _ s
  rcases p with ⟨_,rfl⟩|⟨i,j,u,v,rfl,w,t,e⟩|⟨o,i,j,u,v,_,rfl,w,t,e⟩
  · rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨_,_,_,_,_,_,a,_⟩
    · exact (pair_split a).2
    · exact (tag₀₁ _ (pair_split a).1).elim
    exact (tag₀₂ _ (pair_split a).1).elim
  · rcases q with ⟨_,a⟩|⟨i',j',u',v',a,w',t',e'⟩|⟨_,_,_,_,_,_,a,_⟩
    · exact (tag₀₁ _ (pair_split a).1.symm).elim
    · obtain ⟨rfl,rfl⟩ := pair_split (pair_split a).2
      have r := (down_pair (tag₁ A) (pair i j)).2
      obtain rfl := eq ((down_pair i j).1.trans r) w w'
      obtain rfl := eq ((down_pair i j).2.trans r) t t'
      exact ext fun z => (e z).trans (e' z).symm
    exact (tag₁₂ _ (pair_split a).1).elim
  rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨o',i',j',u',v',_,a,w',t',e'⟩
  · exact (tag₀₂ _ (pair_split a).1.symm).elim
  · exact (tag₁₂ _ (pair_split a).1.symm).elim
  obtain ⟨rfl,k⟩ := pair_split (pair_split a).2
  obtain ⟨rfl,rfl⟩ := pair_split k
  have r := (down_pair o (pair i j)).2.trans (down_pair (tag₂ A) _).2
  obtain rfl := eq ((down_pair i j).1.trans r) w w'
  obtain rfl := eq ((down_pair i j).2.trans r) t t'
  exact e.unique e'

#print axioms unique

end Build

end OmegaY.PTO.Gap.SetTree
