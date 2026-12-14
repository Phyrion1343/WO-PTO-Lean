import OneYTruth.Gap.RowReflect

/-!
# Level bounds for finite valuations and packed records

Two fixed parameters suffice to state pairing and adjoining a single
element. The literal two-sided Def implies both comprehension
principles, but the existence proof can also use the principles
directly without assuming any prior internal truth tables.
In a transitive level closed under them, the valuation domain above a
parameter is then obtained in one successor step. Packing a record and
adjoining it to an existing graph takes seven successor steps.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g : U}

namespace Truth

def twoEnv (x i j : Inside V a) := update (singletonEnv x i) 9 j

theorem two_param (H : HeadData V) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t) (i j : Inside V a)
    {q : Formula} (m : Matrix false q) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val = z ∧ EdgeCode.Sat (inner V a) q (twoEnv x i j) := by
  obtain ⟨v,n,w,l,_⟩ := start r
  obtain ⟨v',n',w',_,l',_,s,e,_⟩ := r.1.push H w l i.property
  obtain ⟨v2,n2,w2,_,l2,h2,s2,e2,pr⟩ := r.1.push H w' l' j.property
  obtain ⟨k,c,hk⟩ := finite_succ H h2
  let σ := update (update (fun _ => n2) 8 n) 9 n'
  obtain ⟨f,p,u⟩ := represent H r m k hk σ (by
    intro h
    apply (c _).mpr
    by_cases b : h = 9
    · subst h; exact .inl ((s2 _).mpr (.inr rfl))
    by_cases a : h = 8
    · subst h; exact .inl ((s2 _).mpr (.inl ((s _).mpr (.inr rfl))))
    simp [σ,b,a])
  obtain ⟨g,y,o⟩ := next.2 f v2 ⟨w2,n2,k,l2,c,p⟩
  have fit (x : Inside V a) {v3 : U} (h : Val.Append V v2 x.val v3) :
      Match V a v3 σ (twoEnv x i j) := by
    intro t
    apply (h.entry H l2).mpr
    by_cases b : t = 9
    · subst t; exact .inl e2
    by_cases a : t = 8
    · subst t; exact .inl (pr _ _ e)
    simp [σ,twoEnv,singletonEnv,b,a]
  refine ⟨g,y,fun z => ?_⟩
  rw [o z]
  constructor
  · rintro ⟨b,z',a',h,e⟩
    exact ⟨⟨z,b⟩,rfl,(u _ a' (push_length H r a' l2 c h) _
      (fit ⟨z,b⟩ h)).mp e⟩
  rintro ⟨x,rfl,t⟩
  obtain ⟨z,a',j⟩ := r.1.2.2 _ w2 _ x.property
  exact ⟨x.property,z,a',j,(u _ a' (push_length H r a' l2 c j) _ (fit x j)).mpr t⟩

end Truth

namespace Levels.History
open Truth

/-- Only fixed-formula comprehension is used below. Its witnesses
need not themselves belong to the level. -/
structure Step (V : ℕ → U → U → Prop) (a b : U) : Prop where
  tr : Head.Trans V a
  one : ∀ i : Inside V a, ∀ {q : Formula}, Matrix false q →
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val = z ∧ EdgeCode.Sat (inner V a) q (singletonEnv x i)
  two : ∀ i j : Inside V a, ∀ {q : Formula}, Matrix false q →
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val = z ∧ EdgeCode.Sat (inner V a) q (twoEnv x i j)

theorem Step.of_def (H : HeadData V) (tr : Head.Trans V a) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t) : Step V a b :=
  ⟨tr,fun i _ m => one_param H r next i m,fun i j _ m => two_param H r next i j m⟩

theorem Step.sub (H : HeadData V) (h : Step V a b) (m : Mem V x a) : Mem V x b := by
  obtain ⟨g,j,e⟩ := h.one ⟨x,m⟩ (.mem 0 8)
  have eq := Check.ext H g x fun z => (e _).trans
    ⟨fun ⟨_,p,l⟩ => p ▸ l,fun l => ⟨⟨z,h.tr _ m _ l⟩,rfl,l⟩⟩
  exact eq ▸ j

theorem Step.level (H : HeadData V) (h : Step V a b) (m : Mem V x a) : Mem V a b := by
  obtain ⟨g,j,e⟩ := h.one ⟨x,m⟩ (.eq 0 0)
  have eq := Check.ext H g a fun z => (e _).trans
    ⟨fun ⟨y,p,_⟩ => p ▸ y.property,fun l => ⟨⟨z,l⟩,rfl,rfl⟩⟩
  exact eq ▸ j

theorem Step.double (h : Step V a b)
    (l : Mem V x a) (r : Mem V y a) : ∃ z, Mem V z b ∧ Graph.Double V z x y := by
  have q : Matrix false (alt (.eq 0 8) (.eq 0 9)) :=
    .neg (.both (.neg (.eq _ _)) (.neg (.eq _ _)))
  obtain ⟨g,j,e⟩ := h.two ⟨x,l⟩ ⟨y,r⟩ q
  refine ⟨g,j,fun z => (e z).trans ?_⟩
  simp (disch := decide) only [EdgeCode.Sat,real_alt,Real,twoEnv,singletonEnv,update_self,
    update_of_ne]
  constructor
  · rintro ⟨w,rfl,eq|eq⟩
    · exact .inl (congrArg Subtype.val eq)
    exact .inr (congrArg Subtype.val eq)
  rintro (rfl|rfl)
  · exact ⟨⟨_,l⟩,rfl,.inl rfl⟩
  exact ⟨⟨_,r⟩,rfl,.inr rfl⟩

theorem Step.add (h : Step V a b)
    (l : Mem V g a) (r : Mem V y a) : ∃ k, Mem V k b ∧ Add V g k y := by
  have q : Matrix false (alt (bel 0 8) (.eq 0 9)) :=
    .neg (.both (.neg (.mem _ _)) (.neg (.eq _ _)))
  obtain ⟨k,j,e⟩ := h.two ⟨g,l⟩ ⟨y,r⟩ q
  refine ⟨k,j,fun z => (e z).trans ?_⟩
  simp (disch := decide) only [EdgeCode.Sat,real_alt,Real,twoEnv,singletonEnv,update_self,
    update_of_ne,bel,inner]
  constructor
  · rintro ⟨w,rfl,eq|eq⟩
    · exact .inl eq
    exact .inr (congrArg Subtype.val eq)
  rintro (m|rfl)
  · exact ⟨⟨_,h.tr _ l _ m⟩,rfl,.inl m⟩
  exact ⟨⟨_,r⟩,rfl,.inr rfl⟩

theorem Step.pair (h : Step V a b) (u : Step V b p)
    (l : Mem V x a) (r : Mem V y a) : ∃ z, Mem V z p ∧ Graph.Pair V z x y := by
  obtain ⟨s,m,f⟩ := h.double l l
  obtain ⟨d,n,q⟩ := h.double l r
  obtain ⟨z,g,t⟩ := u.double m n
  exact ⟨z,g,s,d,f,q,t⟩


structure Closed (V : ℕ → U → U → Prop) (a : U) : Prop where
  pair : ∀ x y, Mem V x a → Mem V y a → ∃ z, Mem V z a ∧ Graph.Pair V z x y
  add : ∀ g y, Mem V g a → Mem V y a → ∃ k, Mem V k a ∧ Add V g k y

theorem Closed.append (H : HeadData V) (h : Closed V a) (tr : Head.Trans V a)
    (w : Mem V H.omega a) (m : Mem V f a) (l : Val.FunctionTo V x f) (r : Mem V y a) :
    ∃ k, Mem V k a ∧ Val.Append V f y k := by
  obtain ⟨n,e,b,_⟩ := l
  obtain ⟨z,q,u⟩ := h.pair n y (tr _ w _ (e _ H.least.1)) r
  obtain ⟨k,j,c⟩ := h.add _ _ m q
  refine ⟨k,j,n,e,b,⟨z,(c _).mpr (.inr rfl),u⟩,fun s => (c s).trans ?_⟩
  exact or_congr Iff.rfl ⟨fun p => p.symm ▸ u,fun p => Val.Bounded.pair_unique H p u⟩

theorem append_to (H : HeadData V) (l : Val.FunctionTo V x f)
    (r : Mem V y x) (h : Val.Append V f y g) : Val.FunctionTo V x g := by
  obtain ⟨n,e,b,o⟩ := l
  obtain ⟨m,p,w⟩ := finite_succ H e
  have he {i t : U} := h.entry (i := i) (y := t) H b
  refine ⟨m,w,⟨?_,?_⟩,?_⟩
  · intro z q
    obtain ⟨n',_,u,_,c⟩ := h
    obtain rfl := Val.same_length H b u
    rcases (c _).mp q with q|q
    · obtain ⟨i,t,d,a⟩ := b.1 _ q
      exact ⟨i,t,(p _).mpr (.inl d),a⟩
    exact ⟨_,_,(p _).mpr (.inr rfl),q⟩
  · intro i q
    rcases (p _).mp q with q|rfl
    · obtain ⟨z,l,v⟩ := b.2 _ q
      refine ⟨z,he.mpr (.inl l),fun u a => ?_⟩
      rcases he.mp a with t|⟨rfl,_⟩
      · exact v _ t
      exact (Canonical.irreflexive H _ q).elim
    refine ⟨y,he.mpr (.inr ⟨rfl,rfl⟩),fun u a => ?_⟩
    exact (he.mp a).elim (fun t => (Canonical.irreflexive H _ (b.domain t)).elim)
      (fun t => t.2)
  intro i z q
  exact (he.mp q).elim (o _ _) (fun t => t.2.symm ▸ r)

theorem empty_to (H : HeadData V) (e : Val.Empty V f) : Val.FunctionTo V x f := by
  obtain ⟨n,z,h⟩ := H.least.1.1
  exact ⟨n,fun b s => H.least.2 b s _ z,
    ⟨fun _ q => (e _ q).elim,fun _ q => (h _ q).elim⟩,fun _ _ ⟨_,q,_⟩ => (e _ q).elim⟩

theorem function_inside (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a)
    (x f : Inside V a) :
    Val.FunctionTo (inner V a) x f ↔ Val.FunctionTo V x.val f.val := by
  let B := Inside.passage H tr w
  constructor
  · rintro ⟨n,h,p,q⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp p,?_⟩
    intro i y e
    obtain ⟨⟨i,rfl⟩,⟨y,rfl⟩⟩ := B.entry_coords e
    exact (B.mem _ _).mp (q _ _ ((B.entry _ _ _).mpr e))
  rintro ⟨n,h,p,q⟩
  let u : Inside V a := ⟨n,tr _ w _ (h _ H.least.1)⟩
  exact ⟨u,(B.finite u).mpr h,(B.onDomain _ _).mpr p,
    fun _ _ e => (B.mem _ _).mpr (q _ _ ((B.entry _ _ _).mp e))⟩

/-- Here no syntax bound on the base level is required. In particular
we need not assume the base level already contains each finite tuple. -/
theorem Step.valuations (H : HeadData V) (h : Step V a b) (closed : Closed V a)
    (w : Mem V H.omega a) (m : Mem V x a) :
    ∃ d, Mem V d b ∧ Val.Domain V x d := by
  let x' : Inside V a := ⟨x,m⟩
  obtain ⟨g,u,p⟩ := h.one x' (Val.functionTo_matrix 8 0)
  have checked (f : U) : Mem V f g ↔ Mem V f a ∧ Val.FunctionTo V x f := by
    rw [p]
    constructor
    · rintro ⟨f,rfl,e⟩
      exact ⟨f.property,(function_inside H h.tr w x' f).mp ((Val.functionTo_real _ _).mp e)⟩
    rintro ⟨q,e⟩
    let f' : Inside V a := ⟨f,q⟩
    exact ⟨f',rfl,(Val.functionTo_real _ _).mpr ((function_inside H h.tr w x' f').mpr e)⟩
  refine ⟨g,u,(Val.domain_iff_local H).mpr ⟨fun _ l => ((checked _).mp l).2,?_,?_⟩⟩
  · obtain ⟨z,e,q⟩ := H.least.1.1
    exact ⟨z,(checked z).mpr ⟨h.tr _ w _ e,empty_to H q⟩,q⟩
  intro f l y e
  obtain ⟨q,n⟩ := (checked _).mp l
  obtain ⟨k,c,p⟩ := closed.append H h.tr w q n (h.tr _ m _ e)
  exact ⟨k,(checked _).mpr ⟨c,append_to H n e p⟩,p⟩


/-- The closure needed for the preceding valuation construction holds
as soon as every pair of parameters has room for two more Def steps. -/
def Room (V : ℕ → U → U → Prop) (a : U) :=
  ∀ x y, Mem V x a → Mem V y a →
    ∃ p q r, Mem V x p ∧ Mem V y p ∧ Step V p q ∧ Step V q r ∧ ∀ z, Mem V z r → Mem V z a

theorem Room.closed (H : HeadData V) (h : Room V a) : Closed V a := by
  constructor
  · intro x y m n
    obtain ⟨p,q,r,l,b,f,g,u⟩ := h _ _ m n
    obtain ⟨z,s,e⟩ := f.pair g l b
    exact ⟨z,u _ s,e⟩
  intro x y m n
  obtain ⟨p,q,r,l,b,f,g,u⟩ := h _ _ m n
  obtain ⟨z,s,e⟩ := f.add l b
  exact ⟨z,u _ (g.sub H s),e⟩

theorem Past.pack (H : HeadData V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a v t) {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : U}
    (s₀ : Step V c₀ c₁) (s₁ : Step V c₁ c₂) (s₂ : Step V c₂ c₃)
    (s₃ : Step V c₃ c₄) (s₄ : Step V c₄ c₅) (s₅ : Step V c₅ c₆) (s₆ : Step V c₆ c₇)
    (mi : Mem V i c₀) (mg : Mem V g c₀) (ma : Mem V a c₀)
    (mv : Mem V v c₀) (mt : Mem V t c₀) : ∃ k, Mem V k c₇ ∧ Runs V i k a := by
  have up₀ (x) (l : Mem V x c₀) := s₁.sub H (s₀.sub H l)
  have up₂ (x) (l : Mem V x c₀) := s₃.sub H (s₂.sub H (up₀ x l))
  have up₄ (x) (l : Mem V x c₀) := s₅.sub H (s₄.sub H (up₂ x l))
  obtain ⟨n,b,d⟩ := s₀.pair s₁ mv mt
  obtain ⟨m,r,u⟩ := s₂.pair s₃ (up₀ _ ma) b
  obtain ⟨z,e,q⟩ := s₄.pair s₅ (up₂ _ mi) r
  obtain ⟨k,s,w⟩ := s₆.add (up₄ _ mg) e
  exact ⟨k,s,h.append H o f w ⟨m,n,q,u,d⟩⟩

/-- An actual successor of the search level contains the compatible
union, provided a fixed-formula comprehension witness is available. -/
theorem Step.past (H : HeadData V) (h : Step V a b) (w : Mem V H.omega a)
    (s : Inside.Syntax V a) (mi : Mem V i a) (o : Head.Ord V i) (sup : Supply V a i) :
    ∃ g, Mem V g b ∧ Pool V a i g ∧ Past V i g := by
  let u : Inside V a := ⟨i,mi⟩
  obtain ⟨g,l,p⟩ := h.one u scan_matrix
  have q : Pool V a i g := by
    intro z
    rw [p]
    constructor
    · rintro ⟨x,rfl,b⟩
      exact (hit_iff H h.tr w s u x).mp ((scan_real _).mp b)
    rintro ⟨j,k,y,m,b,v,e⟩
    let x : Inside V a := ⟨z,h.tr _ b _ e⟩
    exact ⟨x,rfl,(scan_real _).mpr ((hit_iff H h.tr w s u x).mpr ⟨j,k,y,m,b,v,e⟩)⟩
  exact ⟨g,l,q,q.past H o sup⟩

#print axioms Step.valuations
#print axioms Room.closed
#print axioms Past.pack
#print axioms Step.past
end Levels.History
end OmegaY.PTO.Gap.Thin
