import OneYTruth.Gap.SetTreeOrdCode

/-!
# Class choice for the constructible universe

A class containing the numerals and closed under adjunction supports
all formula codes and tuples. Taking it to be the values described
using only ordinal letters gives a definable surjection from a class
of ordinal labels onto the constructible universe.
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

variable {x y r n : Obj A} {P : Obj A → Prop}

structure Stamp (P : Obj A → Prop) : Prop where
  test : Property P
  numerals : ∀ z, mem z (omega A) → P z
  pair : ∀ {x y}, P x → P y → P (SetTree.pair x y)
  add : ∀ {x y z}, P x → P y → Adjoin x y z → P z

theorem stamp_L (A : Arithmetic W D) : Stamp (@L _ W D A) :=
  ⟨class_def,fun _ => (omega_L _).down,fun h k => h.pair k,fun h k a => h.add k a⟩

namespace Stamp

theorem num' (h : Stamp P) (i : N) : P (num A i) := h.numerals _ ((numbers _ _).mpr ⟨_,rfl⟩)

theorem parse {t : ℕ} {p : Obj A} (h : Stamp P)
    (l : mem n (omega A)) (r : P p) (d : Parse.Node (V A) f n t p) : P f := by
  obtain ⟨a,c,u,v,e⟩ := d
  rw [pair_iff.mp u,pair_iff.mp v]
  exact h.pair (h.numerals _ l) (h.pair (h.numerals _ (SetTree.numerals e)) r)

theorem formula (h : Stamp P)
    (d : Parse.Well (V A) f n) : P f := by
  obtain ⟨_,g,l,r⟩ := d
  have k : Property (fun y => mem y g → P y) :=
    fun a => (a.mem (Expr.const _ g)).imp (h.test a)
  refine Property.strong (P := fun y => mem y g → P y) k ?_ f l
  intro z t m
  obtain ⟨n,p,u,q⟩ := r _ m
  have v := u _ (least A).1
  rcases q with ⟨e,i,j,c,mi,mj⟩|⟨e,a,_⟩|⟨e,i,j,c,⟨mi,_⟩,mj,_⟩|⟨e,_,_,a,_⟩
  · have mn := (omega_ord A).1 _ v
    have mp : P p := (pair_iff.mp c).symm ▸ h.pair (h.numerals _ (mn _ mi)) (h.numerals _ (mn _ mj))
    exact e.elim (h.parse v mp) (h.parse v mp)
  · exact h.parse v (t _ (payload e) a) e
  · have e₁ := t _ ((pair_down c).1.trans (payload e)) mi
    have e₂ := t _ ((pair_down c).2.trans (payload e)) mj
    exact h.parse v ((pair_iff.mp c).symm ▸ h.pair e₁ e₂) e
  exact h.parse v (t _ (payload e) a) e


theorem tuple (h : Stamp P) (q : Val.FunctionTo (V A) a f)
    (all : ∀ z, mem z a → P z) : P f := by
  obtain ⟨n,m,t,v⟩ := q
  obtain ⟨w,rfl⟩ := (numbers _ _).mp ((finite _).mp m)
  let B (i : N) (y : Obj A) :=
    ∀ z, mem z y ↔ ∃ j, W lessIndex j i ∧ ∃ u,
      Graph.Entry (V A) f (num A j) u ∧ z = SetTree.pair (num A j) u
  let E (i : N) := W lessIndex w i ∨ ∃ y, P y ∧ B i y
  have defn : Def A (single D) E := by
    refine (Def.rel A lessIndex (Term.const _) (arg D)).or (exObj ?_)
    intro X Γ π r y e
    refine (h.test e.expr).and (allObj ?_)
    intro Y Δ ρ s z h
    refine (h.expr.mem (e.expr.comp s)).iff (exN ?_)
    intro Z Θ τ k j u
    refine (Def.rel A lessIndex u ((r.trans (s.trans k)).num (arg D))).and (exObj ?_)
    intro T Λ σ d x q
    have t := Expr.num A (d.num u)
    exact ((Expr.const _ f).entry t q.expr).and ((h.expr.comp (k.trans d)).eq (t.pair q.expr))
  have ec : P (tag₀ A) := h.numerals _ ((numbers _ _).mpr ⟨_,rfl⟩)
  have a : ∀ i, E i := by
    refine nat_induct defn (.inr ⟨_,ec,fun z => ?_⟩) ?_
    · exact iff_of_false (zero A _) (fun ⟨_,k,_⟩ => A.zero _ k)
    intro i h'
    by_cases z : W lessIndex w (A.raw.S i)
    · exact .inl z
    have k := (A.succ i w).mp z
    obtain ⟨y,r,s⟩ := h'.resolve_left (fun e => A.linear.irrefl _ (A.linear.trans _ _ _ k e))
    obtain ⟨u,q,_⟩ := t.2 (num A i) ((lt_num A _ _).mpr k)
    obtain ⟨n,j⟩ := adjoin y (SetTree.pair (num A i) u)
    have p := h.pair (h.num' i) (all u (v _ _ q))
    refine .inr ⟨_,h.add r p j,fun z => ?_⟩
    rw [j,s]
    constructor
    · rintro (⟨r,m,v⟩|rfl)
      · exact ⟨r,A.linear.trans _ _ _ m (A.lt_succ _),v⟩
      exact ⟨i,A.lt_succ _,u,q,rfl⟩
    rintro ⟨j,m,x,h₁,rfl⟩
    rcases (successor A i _).mp ((lt_num _ _ _).mpr m) with z|z
    · exact .inl ⟨j,(lt_num _ _ _).mp z,x,h₁,rfl⟩
    obtain rfl := injective _ z
    exact .inr (congrArg _ (t.single h₁ q))
  obtain ⟨y,h,e⟩ := (a w).resolve_left (A.linear.irrefl _)
  have m : f = y := by
    apply ext
    intro z
    rw [e]
    constructor
    · intro p
      obtain ⟨j,u,k,q⟩ := t.1 _ p
      obtain ⟨i,a,rfl⟩ := (below_num A _ _).mp k
      exact ⟨_,a,u,⟨z,p,q⟩,pair_iff.mp q⟩
    rintro ⟨_,_,_,h,rfl⟩
    exact entry_iff.mp h
  exact m.symm ▸ h


end Stamp

namespace Letters
theorem coded (ord : Ord c) (m : mem (omega A) c) : Stamp (Coded c c) :=
  ⟨fun h => coded_def c c h,fun _ u => literal (ord.1 _ m _ u),
    fun p q => p.pair q (literal (ord.1 _ m _ ((numbers _ _).mpr ⟨_,rfl⟩))),
    fun p q h => p.add q h⟩

theorem codes (l : Stamp (Coded c c)) (ord : Head.Ord (V A) c) : ∀ i, Support.At c c i := by
  refine Property.induct (P := Support.At c c) (fun e => Support.at_def c c e) ?_
  intro i h m a d t u x v
  have sub (j) (k : mem j i) := h _ k (ord.1 _ m _ k)
  by_cases p : ∃ j, Levels.Before (V A) j i
  · obtain ⟨j,w⟩ := p
    obtain ⟨a₀,d₀,t₀,r⟩ := u.down w.1
    obtain ⟨f,y,g,e⟩ := (u.successor w r).1 _ v
    obtain ⟨_,_,_,_,well⟩ := g.2
    have p := (r.truth.1.1 y).mp g.1
    have q := l.tuple p (sub _ w.1 _ _ _ r)
    exact (l.formula well).defined q
      (ord.1 _ m _ w.1) ⟨a₀,d₀,t₀,r,e⟩
  obtain ⟨j,w,_,_,_,k,z⟩ := (u.limit p x).mp v
  exact sub _ w _ _ _ k x z


theorem formAt_def {j' : X → Obj A} (c : Expr Γ j') (g : Expr Γ p) (r : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun s => ∃ u i j x y, mem u (j' s) ∧ q s = form u i j ∧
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
  exact (ν.mem (c.comp r₃)).and
    (((r.comp r₃).eq ((Expr.const _ (tag₂ A)).pair (ν.pair (α.pair β)))).and
      ((γ.entry α (e.expr.comp d)).and ((γ.entry β f.expr).and
        (describes_def ν (e.expr.comp d) f.expr (z.comp r₃)))))

theorem goodAt_def (c : Expr Γ q) (g : Expr Γ p) :
    Def A Γ (fun x => Good (q x) (q x) (p x)) := by
  refine allObj ?_
  intro Y Δ π m i h
  refine allObj ?_
  intro Z Θ ρ n z k
  let α := g.comp (m.trans n)
  let β := h.expr.comp n
  exact (α.entry β k.expr).imp
    (((k.expr.mem (c.comp (m.trans n))).and (β.eq ((Expr.const _ (tag₀ A)).pair k.expr))).or
      ((cons_def α β k.expr).or (formAt_def (c.comp (m.trans n)) α β k.expr)))

theorem valueAt_def (c : Expr Γ l) (x : Expr Γ p) (y : Expr Γ q) :
    Def A Γ (fun z => Value (l z) (l z) (p z) (q z)) := by
  refine exObj ?_
  intro Y Δ π m g l
  exact (goodAt_def (c.comp m) l.expr).and (l.expr.entry (x.comp m) (y.comp m))


def Read (r x : Obj A) := ∃ c i b, Ord c ∧ Value c c i x ∧ Label b i ∧ Triangle.Join c b r

theorem read_def : Relation (@Read _ W D A) := by
  intro X Γ r x a b
  refine exObj ?_
  intro Y Δ π m c h
  refine exObj ?_
  intro Z Θ ρ n i k
  refine exObj ?_
  intro T Λ τ u z t
  let d := n.trans u
  let v := m.trans d
  let α := h.expr.comp d
  let β := k.expr.comp u
  exact α.ordinal.and ((valueAt_def α β (b.comp v)).and
    ((label_def t.expr β).and (Triangle.join_def α t.expr (a.comp v))))

theorem Read.ord (p : Read r x) : Ord r := by
  obtain ⟨_,_,_,_,_,_,h⟩ := p
  exact h.ord

theorem Read.single (p : Read r x) (q : Read r y) : x = y := by
  obtain ⟨c,i,b,_,k,t,h⟩ := p
  obtain ⟨d,j,e,_,u,v,l⟩ := q
  obtain ⟨rfl,rfl⟩ := h.injective l
  obtain rfl := agree _ _ _ t v
  exact unique _ _ _ _ _ k u

theorem label (s : L x) : ∃ r, Read r x := by
  obtain ⟨i,a,d,t,h,m⟩ := s
  have upper : ∃ c, Ord c ∧ mem i c ∧ mem (omega A) c := by
    rcases compare _ _ h.ord (omega_ord A) with p|rfl|p
    · obtain ⟨c,o,n⟩ := ordinal_next (omega_ord A)
      exact ⟨c,o,o.1 _ n.1 _ p,n.1⟩
    · obtain ⟨c,o,n⟩ := ordinal_next h.ord
      exact ⟨c,o,n.1,n.1⟩
    obtain ⟨c,o,n⟩ := ordinal_next h.ord
    exact ⟨c,o,n.1,o.1 _ n.1 _ p⟩
  obtain ⟨c,o,n,w⟩ := upper
  obtain ⟨i,v⟩ := codes (coded o w) o i n _ _ _ h x m
  obtain ⟨b,f⟩ := code_word o _ _ v
  obtain ⟨r,k⟩ := Triangle.join o f.ord
  exact ⟨r,c,i,b,o,v,f,k⟩


def Select (P : Obj A → Prop) (x : Obj A) :=
  L x ∧ P x ∧ ∃ i, Read i x ∧ ∀ j, mem j i → ∀ y, Read j y → L y → ¬P y

theorem select_def {R : X → Obj A → Prop} (s : Expr Γ p)
    (d : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ {y : Y → Obj A}, Expr Δ y → Def A Δ (fun t => R (π t) (y t))) :
    Def A Γ (fun z => Select (R z) (p z)) := by
  refine (class_def s).and ((d id ⟨fun h => h,fun h => h⟩ s).and (exObj ?_))
  intro Y Δ π m i h
  refine (read_def h.expr (s.comp m)).and (allObj ?_)
  intro Z Θ ρ n j k
  refine (k.expr.mem (h.expr.comp n)).imp (allObj ?_)
  intro T Λ τ u y l
  exact (read_def (k.expr.comp u) l.expr).imp
    ((class_def l.expr).imp (d _ (m.trans (n.trans u)) l.expr).neg)

theorem select (d : Property P) (e : ∃ x, L x ∧ P x) : ∃ x, Select P x := by
  let R (i : Obj A) := ∃ x, Read i x ∧ L x ∧ P x
  have k : Property R := by
    intro X Γ i h
    refine exObj ?_
    intro Y Δ π m x u
    exact (read_def (h.comp m) u.expr).and ((class_def u.expr).and (d u.expr))
  obtain ⟨x,s,p⟩ := e
  obtain ⟨i,t⟩ := label s
  obtain ⟨r,_,⟨y,h,u,w⟩,l⟩ := minimal (P := R) k ⟨_,t.ord,_,t,s,p⟩
  exact ⟨y,u,w,r,h,fun _ m _ a b d => l _ m ⟨_,a,b,d⟩⟩

theorem Select.single (s : Select P x) (t : Select P y) : x = y := by
  obtain ⟨f,p,i,h,u⟩ := s
  obtain ⟨g,q,j,k,v⟩ := t
  rcases compare _ _ h.ord k.ord with m|rfl|m
  · exact (v _ m _ h f p).elim
  · exact h.single k
  exact (u _ m _ k g q).elim

#print axioms select
#print axioms label
#print axioms Read.single

end Letters

end Build

end OmegaY.PTO.Gap.SetTree
