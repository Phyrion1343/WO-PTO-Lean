import OneYTruth.Gap.SetTreeCovered

/-!
# A common support for all earlier history records

The first bound collects descriptions of level elements. A second
application of the uniform family construction collects the levels
themselves, followed by their valuation domains and truth sets.
The construction is independent of the existence of a history at
the current cut.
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

theorem support (c : Obj A) : ∃ b, Support b c := by
  obtain ⟨b,m,h⟩ := closed (double c (omega A))
  exact ⟨b,h,h.trans _ m _ ((mem_double _ _ _).mpr (.inl rfl)),
    h.trans _ m _ ((mem_double _ _ _).mpr (.inr rfl))⟩

theorem code_down (l : Support b c) (ord : Head.Ord (V A) c) :
    ∀ i x, Value b c i x → ∀ y, mem y x → Coded b c y := by
  let P (i : Obj A) := ∀ x, Value b c i x → ∀ y, mem y x → Coded b c y
  have d : Property P := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x v
    refine (value_def b c (k.comp m) v.expr).imp (allObj ?_)
    intro Z Θ ρ n y w
    exact (w.expr.mem (v.expr.comp n)).imp (coded_def b c w.expr)
  refine Property.strong (P := P) d ?_
  rintro i h x ⟨g,p,e⟩ y m
  rcases p _ _ e with ⟨v,rfl⟩|⟨i,j,u,v,rfl,s,t,a⟩|⟨o,i,j,u,v,w,_,_,_,a,d,t,r,k⟩
  · exact literal (l.trans _ v _ m)
  · rcases (a _).mp m with n|rfl
    · exact h i ((down_pair i j).1.trans (down_pair (tag₁ A) _).2) u ⟨g,p,s⟩ _ n
    exact ⟨j,g,p,t⟩
  exact l.stage_code ord _ w _ _ _ r _ ((k _).mp m).1

theorem elements (l : Support b c) (ord : Head.Ord (V A) c) :
    ∃ a, ∀ i, mem i c → ∀ x d t, Stage i x d t → ∀ y, mem y x → mem y a := by
  have dn {i x y} (_ : mem i b) (u : Value b c i x) (m : mem y x) :
      ∃ j, mem j b ∧ Value b c j y := by
    obtain ⟨j,v⟩ := code_down l ord i x u y m
    exact ⟨j,l.code_mem _ _ v,v⟩
  let C : Indexing b := ⟨Value b c,fun a q => value_def _ _ a q,
    fun {_ _ _} _ u v => unique b c _ _ _ u v,dn⟩
  obtain ⟨a,e⟩ := C.collect
  refine ⟨a,fun i m x d t u y k => ?_⟩
  obtain ⟨j,v⟩ := l.stage_code ord _ m _ _ _ u _ k
  exact (e _).mpr ⟨j,l.code_mem _ _ v,v⟩

def Field (n : ℕ) (a d t : Obj A) := if n = 0 then a else if n = 1 then d else t

def Has (n : ℕ) (i y : Obj A) := ∃ a d t, Stage i a d t ∧ Field n a d t = y

theorem field_expr (n : ℕ) (u : Expr Γ p) (v : Expr Γ q) (w : Expr Γ l) :
    Expr Γ (fun z => Field n (p z) (q z) (l z)) := by
  unfold Field
  split_ifs <;> first | exact u | exact v | exact w

theorem has_def (n : ℕ) : Relation (Has (A := A) n) := by
  intro X Γ i y a b
  refine exObj ?_
  intro Y Δ π m x e
  refine exObj ?_
  intro Z Θ ρ k d r
  refine exObj ?_
  intro T Λ τ s t h
  let j := k.trans s
  let l := m.trans j
  exact (stage_def (a.comp l) (e.expr.comp j) (r.expr.comp s) h.expr).and
    ((field_expr n (e.expr.comp j) (r.expr.comp s) h.expr).eq (b.comp l))

theorem has_unique {n : ℕ} (s : Has n i x) (h : Has n i y) : x = y := by
  obtain ⟨_,_,_,a,rfl⟩ := s
  obtain ⟨_,_,_,b,rfl⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := a.unique b
  rfl

theorem field_bound (n : ℕ) (c a : Obj A)
    (k : ∀ i, mem i c → ∀ x d t, Stage i x d t → ∀ y, mem y (Field n x d t) → mem y a) :
    ∃ b, ∀ i, mem i c → ∀ x d t, Stage i x d t → mem (Field n x d t) b := by
  let P (i y : Obj A) := ∃ z, Has n i z ∧ mem y z
  have d : Relation P := by
    intro X Γ i y a b
    refine exObj ?_
    intro Y Δ π m z e
    exact (has_def n (a.comp m) e.expr).and ((b.comp m).mem e.expr)
  obtain ⟨u,e⟩ := powers (P := P) d a c
  refine ⟨u,fun i m x d t s => (e _).mpr ⟨_,m,fun y => ⟨fun q => ?_,?_⟩⟩⟩
  · exact ⟨k _ m _ _ _ s _ q,_,⟨_,_,_,s,rfl⟩,q⟩
  rintro ⟨_,z,h,l⟩
  obtain rfl := has_unique h ⟨_,_,_,s,rfl⟩
  exact l

theorem joint (x y : Obj A) : ∃ b, Closed b ∧ mem x b ∧ mem y b := by
  obtain ⟨b,m,h⟩ := closed (double x y)
  exact ⟨b,h,h.trans _ m _ ((mem_double _ _ _).mpr (.inl rfl)),
    h.trans _ m _ ((mem_double _ _ _).mpr (.inr rfl))⟩

theorem pool (ord : Head.Ord (V A) c) :
    ∃ b, ∀ i, mem i c → ∀ x d t, Stage i x d t → mem (record i x d t) b := by
  obtain ⟨b,l⟩ := support c
  obtain ⟨a,h⟩ := elements l ord
  obtain ⟨u,r⟩ := field_bound 0 c a h
  obtain ⟨v,k,m,w⟩ := joint u (omega A)
  have vd (i) (e : mem i c) (x d t) (s : Stage i x d t) (y) (p : mem y d) : mem y v :=
    k.valuation (k.trans _ m _ (r i e x d t s)) w ((s.truth.1.1 y).mp p)
  have td (i) (e : mem i c) (x d t) (s : Stage i x d t) (y) (p : mem y t) : mem y v := by
    obtain ⟨f,u,n,q,j,_,wf⟩ := s.truth.2.1 _ p
    rw [pair_iff.mp q]
    exact k.pair (k.formula w wf) (vd i e x d t s _ j)
  obtain ⟨b₁,t₁⟩ := field_bound 1 c v vd
  obtain ⟨b₂,t₂⟩ := field_bound 2 c v td
  obtain ⟨p,kp,e₁,e₂⟩ := joint b₁ b₂
  obtain ⟨q,kq,g₁,g₂⟩ := joint c u
  obtain ⟨z,kz,a₁,a₂⟩ := joint p q
  refine ⟨z,fun i m x d t s => ?_⟩
  have i₀ := kz.trans _ a₂ _ (kq.trans _ g₁ _ m)
  have x₀ := kz.trans _ a₂ _ (kq.trans _ g₂ _ (r i m x d t s))
  have d₀ := kz.trans _ a₁ _ (kp.trans _ e₁ _ (t₁ i m x d t s))
  have t₀ := kz.trans _ a₁ _ (kp.trans _ e₂ _ (t₂ i m x d t s))
  exact kz.pair i₀ (kz.pair x₀ (kz.pair d₀ t₀))

#print axioms pool

end Build

end OmegaY.PTO.Gap.SetTree
