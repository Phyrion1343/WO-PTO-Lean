import OneYTruth.Gap.SetTreeClosure

/-!
# All internally finite subsets form a set

The finite enumeration may have nonstandard length. Its range
is built by induction on initial segments using a single set closed
under adjunction. No external finiteness argument is used.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {x y z a b f : Obj A} {p q : X → Obj A}

def Adjoin (a x y : Obj A) := ∀ z, mem z y ↔ mem z a ∨ z = x

structure Closed (b : Obj A) : Prop where
  trans : Head.Trans (V A) b
  empty : mem (num A A.raw.zero) b
  add : ∀ a x, mem a b → mem x b → ∃ y, mem y b ∧ Adjoin a x y

theorem closed (x : Obj A) : ∃ b, mem x b ∧ Closed b := by
  obtain ⟨⟨g,i⟩,rfl⟩ := points x
  obtain ⟨h,l⟩ := Closure.exists_graph g
  let d : Closure.Basis g := ⟨h,l⟩
  obtain ⟨b,k⟩ := cover d.graph
  refine ⟨b,(k _).mpr ⟨_,d.keep i⟩,⟨?_,?_,?_⟩⟩
  · intro u m v r
    obtain ⟨j,rfl⟩ := (k _).mp m
    obtain ⟨w,_,rfl⟩ := mem_node.mp r
    exact (k _).mpr ⟨w,rfl⟩
  · exact (k _).mpr ⟨A.raw.zero,ext fun z => iff_of_false (d.empty z) (zero A z)⟩
  intro a x p q
  obtain ⟨u,rfl⟩ := (k _).mp p
  obtain ⟨v,rfl⟩ := (k _).mp q
  exact ⟨_,(k _).mpr ⟨_,rfl⟩,d.insert u v⟩

theorem adjoin (x y : Obj A) : ∃ z, Adjoin x y z := by
  obtain ⟨b,m,h⟩ := closed (double x y)
  obtain ⟨z,_,t⟩ := h.add x y (h.trans _ m _ ((mem_double _ _ _).mpr (.inl rfl)))
    (h.trans _ m _ ((mem_double _ _ _).mpr (.inr rfl)))
  exact ⟨z,t⟩

theorem Closed.double (h : Closed b) (p : mem x b) (q : mem y b) :
    mem (SetTree.double x y) b := by
  obtain ⟨v,l,s⟩ := h.add _ _ h.empty p
  obtain ⟨u,k,t⟩ := h.add _ _ l q
  have e : u = SetTree.double x y := by
    apply ext
    intro z
    rw [t,s,mem_double,or_iff_right (zero A _)]
  exact e ▸ k

theorem Closed.pair (h : Closed b) (p : mem x b) (q : mem y b) : mem (SetTree.pair x y) b :=
  h.double (h.double p p) (h.double p q)

theorem finite (x : Obj A) : Val.Finite (V A) x ↔ mem x (omega A) :=
  ⟨fun p => p _ (least A).1,fun q a h => (least A).2 a h _ q⟩

theorem Expr.domain (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun x => Graph.OnDomain (V A) (p x) (q x)) := by
  let σ (x : X) (i : ℕ) := if i = 0 then p x else q x
  have t (i) : Expr Γ (fun x => σ x i) := by
    unfold σ; split_ifs <;> first | exact a | exact b
  exact (matrix (Val.onDomain_matrix 0 1) (fun _ _ => False) t).congr
    fun _ => Graph.onDomain_real 0 1

theorem Expr.functionTo (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun x => Val.FunctionTo (V A) (p x) (q x)) := by
  let σ (x : X) (i : ℕ) := if i = 0 then p x else q x
  have t (i) : Expr Γ (fun x => σ x i) := by
    unfold σ; split_ifs <;> first | exact a | exact b
  exact (matrix (Val.functionTo_matrix 0 1) (fun _ _ => False) t).congr
    fun _ => Val.functionTo_real 0 1

theorem Expr.surj {r : X → Obj A} (a : Expr Γ p) (b : Expr Γ q) (c : Expr Γ r) :
    Def A Γ (fun x => Graph.Surj (V A) (p x) (q x) (r x)) := by
  refine (a.domain b).and (allObj ?_)
  intro Y Δ π m z d
  refine (d.expr.mem (c.comp m)).iff (exObj ?_)
  intro Z Θ ρ n t l
  exact (a.comp (m.trans n)).entry l.expr (d.expr.comp n)

theorem Expr.subset (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun x => ∀ z, SetTree.mem z (p x) → SetTree.mem z (q x)) := by
  refine allObj ?_
  intro Y Δ π m z d
  exact (d.expr.mem (a.comp m)).imp (d.expr.mem (b.comp m))

theorem nat_induct {P : N → Prop} (d : Def A (single D) P) (e : P A.raw.zero)
    (s : ∀ i, P i → P (A.raw.S i)) : ∀ i, P i := by
  refine A.nat_induct P d.close ?_
  intro i h
  rcases A.pred i with rfl|⟨j,rfl⟩
  · exact e
  exact s j (h j (A.lt_succ _))

def Image (f n y : Obj A) :=
  ∀ z, mem z y ↔ ∃ i, mem i n ∧ Graph.Entry (V A) f i z

theorem Expr.image {r : X → Obj A} (a : Expr Γ p) (b : Expr Γ q) (c : Expr Γ r) :
    Def A Γ (fun x => Image (p x) (q x) (r x)) := by
  refine allObj ?_
  intro Y Δ π m z d
  refine (d.expr.mem (c.comp m)).iff (exObj ?_)
  intro Z Θ ρ n t l
  exact (l.expr.mem (b.comp (m.trans n))).and
    ((a.comp (m.trans n)).entry l.expr (d.expr.comp n))

theorem Closed.range {n : N} (h : Closed b) (t : Graph.OnDomain (V A) f (num A n))
    (sub : ∀ i z, Graph.Entry (V A) f i z → mem z b) :
    ∃ y, mem y b ∧ Image f (num A n) y := by
  let P (i : N) := W lessIndex n i ∨ ∃ y, mem y b ∧ Image f (num A i) y
  have d : Def A (single D) P := by
    refine (Def.rel A lessIndex (Term.const n) (arg D)).or (exObj ?_)
    intro Y Δ π m y l
    exact (l.expr.mem (Expr.const _ b)).and
      ((Expr.const _ f).image (Expr.num A (m.num (arg D))) l.expr)
  have u : ∀ i, P i := by
    refine nat_induct d (.inr ⟨_,h.empty,?_⟩) ?_
    · exact fun z => iff_of_false (zero _ _) (fun ⟨_,l,_⟩ => zero A _ l)
    intro i k
    by_cases e : W lessIndex n (A.raw.S i)
    · exact .inl e
    have l := (A.succ _ _).mp e
    obtain ⟨y,p,q⟩ := k.resolve_left (fun v =>
      A.linear.irrefl _ (A.linear.trans _ _ _ l v))
    obtain ⟨z,r,_⟩ := t.2 (num A i) ((lt_num _ _ _).mpr l)
    obtain ⟨w,a,c⟩ := h.add _ _ p (sub _ _ r)
    refine .inr ⟨_,a,fun u => ?_⟩
    rw [c,q]
    constructor
    · rintro (⟨j,m,v⟩|rfl)
      · exact ⟨_,(successor _ _ _).mpr (.inl m),v⟩
      exact ⟨_,(successor _ _ _).mpr (.inr rfl),r⟩
    rintro ⟨j,m,v⟩
    rcases (successor _ _ _).mp m with m|rfl
    · exact .inl ⟨_,m,v⟩
    exact .inr (t.single v r)
  exact (u n).resolve_left (A.linear.irrefl _)

def IsFinite (a : Obj A) := ∃ n f, Val.Finite (V A) n ∧ Graph.Surj (V A) f n a

theorem Expr.fin (h : Expr Γ p) : Def A Γ (fun x => IsFinite (p x)) := by
  refine exObj ?_
  intro Y Δ π m i a
  refine exObj ?_
  intro Z Θ ρ n f k
  exact (((a.expr.comp n).mem (Expr.const _ (omega A))).congr
    (fun _ => (finite _).symm)).and
    (k.expr.surj (a.expr.comp n) (h.comp (m.trans n)))

theorem Closed.finite (h : Closed b) (sub : ∀ z, mem z a → mem z b) (p : IsFinite a) : mem a b := by
  obtain ⟨n,f,u,t,v⟩ := p
  obtain ⟨i,rfl⟩ := (numbers A _).mp ((SetTree.finite _).mp u)
  obtain ⟨y,l,r⟩ := h.range t (fun x z e => sub _ ((v _).mpr ⟨_,e⟩))
  have q : y = a := by
    apply ext
    intro z
    exact (r z).trans ((exists_congr fun _ =>
      and_iff_right_of_imp (fun e => t.domain e)).trans (v z).symm)
  exact q ▸ l

theorem subsets (x : Obj A) :
    ∃ y : Obj A, ∀ z, mem z y ↔ (∀ u, mem u z → mem u x) ∧ IsFinite z := by
  obtain ⟨b,m,h⟩ := closed x
  have d : Property (fun z => (∀ u, mem u z → mem u x) ∧ IsFinite z) :=
    fun a => (a.subset (Expr.const _ _)).and a.fin
  obtain ⟨y,k⟩ := d.separate b
  exact ⟨y,fun z => (k _).trans (and_iff_right_of_imp (fun ⟨s,t⟩ =>
    h.finite (fun u v => h.trans _ m _ (s _ v)) t))⟩

#print axioms subsets

end OmegaY.PTO.Gap.SetTree
