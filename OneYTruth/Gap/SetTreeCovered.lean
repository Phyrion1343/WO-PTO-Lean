import OneYTruth.Gap.SetTreeUnique

/-!
# Earlier level elements all admit descriptions

The code for a parameter tuple is assembled by induction on its
internal length. A description of a member of a level is a formula
over an earlier level, together with a description of its parameters.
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
variable {a b c d e f g i j k t u v w z : Obj A} {p q o : X → Obj A}

variable {r x y : Obj A}

structure Support (b c : Obj A) : Prop extends Closed b where
  cut : mem c b
  omega : mem (SetTree.omega A) b

namespace Support
variable (l : Support b c)

theorem number (l : Support b c) (i : N) : mem (num A i) b :=
  l.trans _ l.omega _ ((numbers A _).mpr ⟨i,rfl⟩)

theorem lit (l : Support b c) (h : mem x b) : mem (Build.lit x) b :=
  l.double (l.double (l.number _) (l.number _)) (l.double (l.number _) h)

theorem cons (l : Support b c) (p : mem i b) (q : mem j b) : mem (Build.cons i j) b :=
  l.pair (l.number _) (l.pair p q)

theorem form (l : Support b c) (m : mem u c) (p : mem i b) (q : mem j b) :
    mem (Build.form u i j) b := l.pair (l.number _) (l.pair (l.trans _ l.cut _ m) (l.pair p q))

include l in
theorem code_mem : ∀ i, ∀ x, Value b c i x → mem i b := by
  have d : Property (fun i => ∀ x, Value b c i x → mem i b) := by
    intro X Γ i k
    refine allObj ?_
    intro Y Δ π m x h
    exact (value_def b c (k.comp m) h.expr).imp ((k.comp m).mem (Expr.const _ _))
  refine Property.strong (P := fun i => ∀ x, Value b c i x → mem i b) d ?_
  rintro i h x ⟨g,p,k⟩
  rcases p _ _ k with ⟨m,rfl⟩|⟨i,j,x,y,rfl,u,v,_⟩|⟨o,i,j,x,y,m,rfl,u,v,_⟩
  · exact l.lit m
  · have a := (down_pair (tag₁ A) (pair i j)).2
    exact l.cons (h i ((down_pair i j).1.trans a) x ⟨g,p,u⟩)
      (h j ((down_pair i j).2.trans a) y ⟨g,p,v⟩)
  have a := (down_pair o (pair i j)).2.trans (down_pair (tag₂ A) _).2
  exact l.form m (h i ((down_pair i j).1.trans a) x ⟨g,p,u⟩)
    (h j ((down_pair i j).2.trans a) y ⟨g,p,v⟩)

include l in
theorem tuple (q : Val.FunctionTo (V A) a f)
    (all : ∀ z, mem z a → Coded b c z) : Coded b c f := by
  obtain ⟨n,m,t,v⟩ := q
  obtain ⟨w,rfl⟩ := (numbers _ _).mp ((finite _).mp m)
  let B (i : N) (y : Obj A) :=
    ∀ z, mem z y ↔ ∃ j, W lessIndex j i ∧ ∃ u,
      Graph.Entry (V A) f (num A j) u ∧ z = pair (num A j) u
  let P (i : N) := W lessIndex w i ∨ ∃ y, Coded b c y ∧ B i y
  have defn : Def A (single D) P := by
    refine (Def.rel A lessIndex (Term.const _) (arg D)).or (exObj ?_)
    intro X Γ π r y e
    refine (coded_def b c e.expr).and (allObj ?_)
    intro Y Δ ρ s z h
    refine (h.expr.mem (e.expr.comp s)).iff (exN ?_)
    intro Z Θ τ k j u
    refine (Def.rel A lessIndex u ((r.trans (s.trans k)).num (arg D))).and (exObj ?_)
    intro T Λ σ d x q
    have t := Expr.num A (d.num u)
    exact ((Expr.const _ f).entry t q.expr).and ((h.expr.comp (k.trans d)).eq (t.pair q.expr))
  have ec : Coded b c (tag₀ A) := literal l.empty
  have a : ∀ i, P i := by
    refine nat_induct defn (.inr ⟨_,ec,fun z => ?_⟩) ?_
    · exact iff_of_false (zero A _) (fun ⟨_,k,_⟩ => A.zero _ k)
    intro i h
    by_cases z : W lessIndex w (A.raw.S i)
    · exact .inl z
    have k := (A.succ i w).mp z
    obtain ⟨y,r,s⟩ := h.resolve_left (fun e => A.linear.irrefl _ (A.linear.trans _ _ _ k e))
    obtain ⟨u,q,_⟩ := t.2 (num A i) ((lt_num A _ _).mpr k)
    obtain ⟨n,j⟩ := adjoin y (pair (num A i) u)
    have p := (literal (c := c) (l.number i)).pair (all u (v _ _ q)) ec
    refine .inr ⟨_,r.add p j,fun z => ?_⟩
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

def At (b c i : Obj A) :=
  mem i c → ∀ a d t, Stage i a d t → ∀ x, mem x a → Coded b c x

theorem at_def (b c : Obj A) (e : Expr Γ p) : Def A Γ (fun x => At b c (p x)) := by
  refine (e.mem (Expr.const _ _)).imp (allObj ?_)
  intro Y Δ π m a l
  refine allObj ?_
  intro Z Θ ρ n d k
  refine allObj ?_
  intro T Λ τ r t w
  let u := n.trans r
  refine (stage_def (e.comp (m.trans u)) (l.expr.comp u) (k.expr.comp r) w.expr).imp (allObj ?_)
  intro B Φ σ h x s
  exact (s.expr.mem (l.expr.comp (u.trans h))).imp (coded_def b c s.expr)

include l in
theorem stage_code (ord : Head.Ord (V A) c) : ∀ i, At b c i := by
  refine Property.induct (P := At b c) (fun e => at_def b c e) ?_
  intro i h m a d t u x v
  have sub (j) (k : mem j i) := h _ k (ord.1 _ m _ k)
  by_cases p : ∃ j, Levels.Before (V A) j i
  · obtain ⟨j,w⟩ := p
    obtain ⟨a₀,d₀,t₀,r⟩ := u.down w.1
    obtain ⟨f,y,g,e⟩ := (u.successor w r).1 _ v
    obtain ⟨_,_,_,_,well⟩ := g.2
    have p := (r.truth.1.1 y).mp g.1
    have q := l.tuple p (sub _ w.1 _ _ _ r)
    exact (literal (l.toClosed.formula l.omega well)).defined q
      (ord.1 _ m _ w.1) ⟨a₀,d₀,t₀,r,e⟩
  obtain ⟨j,w,_,_,_,k,z⟩ := (u.limit p x).mp v
  exact sub _ w _ _ _ k x z

end Support

#print axioms Support.stage_code

end Build

end OmegaY.PTO.Gap.SetTree
