import OneYTruth.Gap.Mixed

/-!
# Valuation domains in transitive substructures

All quantifiers in the local test are bounded by the named ω, the
level, a valuation set, a graph, its domain or one of its ordered
pairs. A missing function in the ambient model would have a shortest
missing prefix by bounded separation and regularity. Thus the test
suffices even when the number objects are externally nonstandard.
-/
namespace OmegaY.PTO.Gap.Thin.Val
open OneY.PairPTO.ACA.Second Reduct Function Formula
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}
  {a v f n g w i y : U}

/-- The closure part of a valuation certificate, with no quantification
over functions outside the candidate valuation set. -/
def Local (V : ℕ → U → U → Prop) (a v : U) : Prop :=
  (∀ f, Mem V f v → FunctionTo V a f) ∧ (∃ f, Mem V f v ∧ Empty V f) ∧
    ∀ f, Mem V f v → ∀ x, Mem V x a → ∃ w, Mem V w v ∧ Append V f x w

namespace Bounded

def every (x y : ℕ) (p : Formula) : Formula := .neg (bounded x y (.neg p))

theorem every_small {p : Formula} {x y : ℕ} (n : x ≠ y) (m : Matrix true p) :
    Matrix true (every x y p) := .neg (.bd _ _ n (.neg m))

theorem every_real {x y : ℕ} (ne : x ≠ y) (p : Formula) :
    (every x y p).Real V D σ ζ ↔ ∀ u, Mem V u (σ y) → p.Real V D (update σ x u) ζ := by
  simp only [every,bounded,bel,Real,Mem,update_self,update_of_ne ne.symm,
    not_exists,not_and,not_not]

theorem alt_small {p q : Formula} (l : Matrix true p) (r : Matrix true q) :
    Matrix true (alt p q) := .neg (.both (.neg l) (.neg r))

theorem imp_small {p q : Formula} (l : Matrix true p) (r : Matrix true q) :
    Matrix true (p.imp q) := .neg (.both l (.neg r))

/-- Zero and successor exhaust all internal natural numbers. -/
def shape := alt (every 8 0 (.neg (.eq 8 8)))
  (bounded 8 0 (.and (every 9 8 (bel 9 0)) (every 9 0 (alt (bel 9 8) (.eq 9 8)))))

theorem shape_small : Matrix true shape :=
  alt_small (every_small (by decide) (.neg (.eq _ _))) (.bd _ _ (by decide)
    (.both (every_small (by decide) (.mem _ _))
      (every_small (by decide) (alt_small (.mem _ _) (.eq _ _)))))

theorem shape_real :
    shape.Real V D σ ζ ↔ Empty V (σ 0) ∨ ∃ p, Mem V p (σ 0) ∧ Check.Succ V p (σ 0) := by
  simp (disch := decide) only [shape,real_alt,bounded,every_real,bel,Real,
    update_self,update_of_ne,Empty,Mem,Check.Succ]
  constructor
  · rintro (h|⟨p,l,b,c⟩)
    · exact .inl (fun x e => h x e trivial)
    exact .inr ⟨p,l,fun z => ⟨c z,fun a => a.elim (b z) (fun t => t.symm ▸ l)⟩⟩
  · rintro (h|⟨p,l,b⟩)
    · exact .inl (fun x e => (h x e).elim)
    exact .inr ⟨p,l,fun z e => (b _).mpr (.inl e),fun z => (b _).mp⟩

theorem decompose (H : HeadData V) (hn : Mem V n H.omega) :
    Empty V n ∨ ∃ p, Mem V p n ∧ Check.Succ V p n := by
  have fr : ¬ shape.free false 2 := by simp [shape,every,bounded,bel,alt,free]
  obtain ⟨s,t⟩ := separate H _ shape_small fr (fun _ => H.omega)
  simp only [shape_real,update_self] at t
  have ind : Head.Inductive V s := by
    obtain ⟨x,m,e⟩ := H.least.1.1
    refine ⟨⟨x,(t _).mpr ⟨m,.inl e⟩,e⟩,?_⟩
    intro z hz
    obtain ⟨u,b,c⟩ := H.least.1.2 z ((t z).mp hz).1
    exact ⟨u,(t u).mpr ⟨b,.inr ⟨z,(c _).mpr (.inr rfl),c⟩⟩,c⟩
  exact ((t _).mp (H.least.2 s ind n hn)).2

theorem pair_unique (H : HeadData V) {u t : U} (p : Graph.Pair V u i y)
    (q : Graph.Pair V t i y) : u = t := by
  obtain ⟨s,d,l,r,b⟩ := p
  obtain ⟨s',d',l',r',c⟩ := q
  obtain rfl := Check.ext H s s' fun x => (l x).trans (l' x).symm
  obtain rfl := Check.ext H d d' fun x => (r x).trans (r' x).symm
  exact Check.ext H u t fun x => (b x).trans (c x).symm

/-- Slots 4,5 and 6 are reserved for looking inside ordered pairs. -/
def ordered (z x y : ℕ) : Formula := bounded 4 z (bounded 5 z
  ((Delta.dbl 4 x x).and ((Delta.dbl 5 x y).and (Delta.dbl z 4 5))))

theorem ordered_small {z x y : ℕ} (a : Delta.Clean z) : Matrix true (ordered z x y) :=
  .bd _ _ (by unfold Delta.Clean at a; omega) (.bd _ _ (by unfold Delta.Clean at a; omega)
    (.both (Delta.dbl_small (by decide)) (.both (Delta.dbl_small (by decide))
      (Delta.dbl_small (by unfold Delta.Clean at a; omega)))))

theorem ordered_real {z x y : ℕ} (a : Delta.Clean z) (b : Delta.Clean x)
    (c : Delta.Clean y) :
    (ordered z x y).Real V D σ ζ ↔ Graph.Pair V (σ z) (σ x) (σ y) := by
  unfold Delta.Clean at a b c
  simp (disch := omega) only [ordered,bounded,bel,Real,Delta.dbl_real,
    update_self,update_of_ne,Graph.Pair]
  exact ⟨fun ⟨s,_,d,_,l,r,h⟩ => ⟨s,d,l,r,h⟩,
    fun ⟨s,d,l,r,h⟩ => ⟨s,(h _).mpr (.inl rfl),d,(h _).mpr (.inr rfl),l,r,h⟩⟩

/-- Arguments are drawn from slots 0 and 8–15. Scratch variables
16 through 19 are bound inside this predicate. -/
def Clean (x : ℕ) := x = 0 ∨ 8 ≤ x ∧ x < 16
def graph (a f n : ℕ) : Formula :=
  .and (every 16 f (bounded 17 n (bounded 18 a (ordered 16 17 18))))
    (every 17 n (bounded 18 a (.and (Delta.entry f 17 18)
      (every 19 a (.imp (Delta.entry f 17 19) (.eq 19 18))))))

def GraphOn (V : ℕ → U → U → Prop) (a f n : U) :=
  Graph.OnDomain V f n ∧ ∀ i y, Graph.Entry V f i y → Mem V y a

theorem graph_small {a f n : ℕ} (l : Clean a) (b : Clean f) (c : Clean n) :
    Matrix true (graph a f n) := by
  unfold Clean at l b c
  have u : Delta.Clean f := by unfold Delta.Clean; omega
  exact .both (every_small (by omega) (.bd _ _ (by omega) (.bd _ _ (by omega)
    (ordered_small (.inr (by decide))))))
    (every_small (by omega) (.bd _ _ (by omega) (.both (Delta.entry_small u)
      (every_small (by omega) (imp_small (Delta.entry_small u) (.eq _ _))))))

theorem graph_real {a f n : ℕ} (l : Clean a) (b : Clean f) (c : Clean n) :
    (graph a f n).Real V D σ ζ ↔ GraphOn V (σ a) (σ f) (σ n) := by
  unfold Clean at l b c
  simp (disch := first | (unfold Delta.Clean; omega) | omega) only
    [graph,every_real,bounded,bel,Real,real_imp,ordered_real,Delta.entry_real,
      update_self,update_of_ne,Mem]
  constructor
  · rintro ⟨clean,total⟩
    have rng (i y : U) (e : Graph.Entry V (σ f) i y) : Mem V y (σ a) := by
      obtain ⟨p,m,h⟩ := e
      obtain ⟨x,_,u,t,q⟩ := clean p m
      exact (h.injective q).2.symm ▸ t
    refine ⟨⟨?_,?_⟩,rng⟩
    · intro z m
      obtain ⟨x,h,y,_,d⟩ := clean z m
      exact ⟨x,y,h,d⟩
    intro x m
    obtain ⟨y,_,e,b⟩ := total x m
    exact ⟨y,e,fun z k => b z (rng _ _ k) k⟩
  · rintro ⟨⟨clean,total⟩,rng⟩
    constructor
    · intro z m
      obtain ⟨x,y,h,d⟩ := clean z m
      exact ⟨x,h,y,rng x y ⟨z,m,d⟩,d⟩
    intro x m
    obtain ⟨y,e,b⟩ := total x m
    exact ⟨y,rng x y e,e,fun z _ => b z⟩

def Prefix (V : ℕ → U → U → Prop) (a v f n : U) :=
  ∃ g, Mem V g v ∧ GraphOn V a g n ∧ ∀ z, Mem V z g → Mem V z f

/-- The given graph occupies slot 8, its length 9, its target set
10, and the candidate valuation domain 11. -/
def missing : Formula := .and (alt (bel 0 9) (.eq 0 9))
  (.neg (bounded 12 11 (.and (graph 10 12 0) (every 13 12 (bel 13 8)))))

theorem missing_small : Matrix true missing :=
  .both (alt_small (.mem _ _) (.eq _ _)) (.neg (.bd _ _ (by decide)
    (.both (graph_small (by unfold Clean; omega) (by unfold Clean; omega) (by unfold Clean; omega))
      (every_small (by decide) (.mem _ _)))))

theorem missing_fresh : ¬missing.free false 2 := by
  simp [missing,graph,every,ordered,Delta.dbl,Delta.entry,free,Formula.imp,alt,bel,bounded]

theorem missing_real :
    missing.Real V D σ ζ ↔ (Mem V (σ 0) (σ 9) ∨ σ 0 = σ 9) ∧
      ¬Prefix V (σ 10) (σ 11) (σ 8) (σ 0) := by
  simp (disch := first | decide | (unfold Clean; omega)) only
    [missing,real_alt,Real,bel,Mem,bounded,every_real,Prefix,graph_real,
      update_self,update_of_ne]

theorem base (H : HeadData V) (L : Local V a v) (m : Empty V n) :
    Prefix V a v f n := by
  obtain ⟨e,l,t⟩ := L.2.1
  obtain ⟨b,_,g,r⟩ := L.1 _ l
  have eq : b = n := by
    apply Check.ext H
    intro z
    have empty : ¬Mem V z b := by
      intro u
      obtain ⟨_,⟨s,b',_⟩,_⟩ := g.2 z u
      exact t _ b'
    exact iff_of_false empty (m _)
  exact ⟨e,l,⟨eq ▸ g,r⟩,fun z b => (t z b).elim⟩

theorem extend (H : HeadData V) (L : Local V a v) (given : GraphOn V a f n)
    {m p : U} (pn : Mem V p n) (s : Check.Succ V p m)
    (ok : Prefix V a v f p) : Prefix V a v f m := by
  obtain ⟨g,hg,⟨len,_⟩,sub⟩ := ok
  obtain ⟨x,e,_⟩ := given.1.2 p pn
  obtain ⟨w,hw,app⟩ := L.2.2 g hg x (given.2 _ _ e)
  obtain ⟨q,_,d,r⟩ := L.1 w hw
  have next := app.length H len d
  have eq := Check.ext H q m fun z => (next z).trans (s z).symm
  refine ⟨w,hw,⟨eq ▸ d,r⟩,?_⟩
  obtain ⟨u,_,g',_,a'⟩ := app
  obtain rfl := same_length H len g'
  intro z hz
  rcases (a' _).mp hz with old|new
  · exact sub _ old
  obtain ⟨b,mb,hb⟩ := e
  exact (pair_unique H new hb).symm ▸ mb

/-- A shortest missing length is impossible. Quantification over
potential prefixes only ranges over the candidate set. -/
theorem prefixes (H : HeadData V) (L : Local V a v) (hn : Finite V n)
    (given : GraphOn V a f n) : Prefix V a v f n := by
  by_contra bad
  let σ : ℕ → U := update (update (update (update (fun _ => H.omega) 8 f) 9 n) 10 a) 11 v
  let P := fun m => (Mem V m n ∨ m = n) ∧ ¬Prefix V a v f m
  have read (m : U) : missing.Real V (fun _ => True) (update σ 0 m) (fun _ _ => False) ↔ P m := by
    simp (disch := decide) only [missing_real,P,σ,update_self,update_of_ne]
  have w : σ 1 = H.omega := by simp [σ]
  have num := hn H.omega H.least.1
  have non : ∃ x, Mem V x (σ 1) ∧ P x := by
    rw [w]
    exact ⟨n,num,.inr rfl,bad⟩
  obtain ⟨m,hm,⟨le,no⟩,min⟩ := _root_.OmegaY.PTO.Gap.Thin.Canonical.minimum H missing missing_small missing_fresh σ P read non
  rw [w] at hm min
  rcases decompose H hm with e|⟨p,hp,s⟩
  · exact no (base H L e)
  have pn : Mem V p n := le.elim (fun l => (omega_ord H).2 _ num _ l p hp)
    (fun q => q ▸ hp)
  have ok : Prefix V a v f p :=
    Classical.byContradiction fun h => min p hp ((omega_sub H) _ hm _ hp) ⟨.inl pn,h⟩
  exact no (extend H L given pn s ok)

theorem full (H : HeadData V) (L : Local V a v) (fn : FunctionTo V a f) : Mem V f v := by
  obtain ⟨n,num,len,rng⟩ := fn
  obtain ⟨g,m,⟨d,_⟩,sub⟩ := prefixes H L num (f := f) ⟨len,rng⟩
  have eq : f = g := by
    apply Check.ext H
    intro z
    refine ⟨fun l => ?_,sub z⟩
    obtain ⟨i,y,b,p⟩ := len.1 z l
    obtain ⟨u,⟨t,mt,q⟩,_⟩ := d.2 i b
    obtain rfl := len.single (x := i) (y := y) (z := u) ⟨z,l,p⟩ ⟨t,sub t mt,q⟩
    exact (pair_unique H p q).symm ▸ mt
  exact eq.symm ▸ m

end Bounded

theorem domain_iff_local (H : HeadData V) : Domain V a v ↔ Local V a v :=
  ⟨fun h => ⟨fun f => (h.1 f).mp,h.2⟩,
    fun h => ⟨fun f => ⟨h.1 f,Bounded.full H h⟩,h.2⟩⟩

namespace Bounded

/-- Evaluate inside the named ω. The range is restricted to the given
level because the local test has already checked every member. -/
def grows : Formula := bounded 13 8 (.and (graph 9 11 13)
  (.and (bounded 14 15 (ordered 14 13 12))
    (.and (every 14 15 (alt (bel 14 11) (ordered 14 13 12)))
      (every 14 11 (bel 14 15)))))

theorem grows_small : Matrix true grows :=
  .bd _ _ (by decide) (.both
    (graph_small (by unfold Clean; omega) (by unfold Clean; omega) (by unfold Clean; omega))
    (.both (.bd _ _ (by decide) (ordered_small (.inr (by decide))))
      (.both (every_small (by decide) (alt_small (.mem _ _) (ordered_small (.inr (by decide)))))
        (every_small (by decide) (.mem _ _)))))

def Grows (V : ℕ → U → U → Prop) (w a f x g : U) :=
  ∃ n, Mem V n w ∧ GraphOn V a f n ∧
    (∃ z, Mem V z g ∧ Graph.Pair V z n x) ∧
    (∀ z, Mem V z g → Mem V z f ∨ Graph.Pair V z n x) ∧
    ∀ z, Mem V z f → Mem V z g

theorem grows_real :
    grows.Real V D σ ζ ↔ Grows V (σ 8) (σ 9) (σ 11) (σ 12) (σ 15) := by
  simp (disch := first | (unfold Clean; omega) | (unfold Delta.Clean; omega) | decide) only
    [grows,bounded,bel,Real,graph_real,ordered_real,every_real,real_alt,
      update_self,update_of_ne,Grows,Mem]

theorem grows_iff (H : HeadData V) (ok : FunctionTo V a f) (x : U) :
    Grows V H.omega a f x g ↔ Append V f x g := by
  constructor
  · rintro ⟨n,num,⟨d,_⟩,⟨z,m,h⟩,q,e⟩
    refine ⟨n,fun _ b => H.least.2 _ b _ num,d,⟨z,m,h⟩,fun t => ⟨q t,?_⟩⟩
    rintro (u|p)
    · exact e _ u
    exact (pair_unique H p h).symm ▸ m
  · obtain ⟨_,_,_,r⟩ := ok
    rintro ⟨n,num,d,p,eq⟩
    exact ⟨n,num _ H.least.1,⟨d,r⟩,p,fun t => (eq _).mp,fun t u => (eq _).mpr (.inl u)⟩

/-- Parameter slots 8, 9, 10 are ω, the level a and the candidate v. -/
def checker : Formula :=
  .and (every 11 10 (bounded 13 8 (graph 9 11 13)))
    (.and (bounded 11 10 (every 12 11 (.neg (.eq 12 12))))
      (every 11 10 (every 12 9 (bounded 15 10 grows))))

theorem checker_small : Matrix true checker :=
  .both (every_small (by decide) (.bd _ _ (by decide)
    (graph_small (by unfold Clean; omega) (by unfold Clean; omega) (by unfold Clean; omega))))
    (.both (.bd _ _ (by decide) (every_small (by decide) (.neg (.eq _ _))))
      (every_small (by decide) (every_small (by decide) (.bd _ _ (by decide) grows_small))))

def Checked (V : ℕ → U → U → Prop) (w a v : U) :=
  (∀ f, Mem V f v → ∃ n, Mem V n w ∧ GraphOn V a f n) ∧
  (∃ f, Mem V f v ∧ Empty V f) ∧
  ∀ f, Mem V f v → ∀ x, Mem V x a → ∃ g, Mem V g v ∧ Grows V w a f x g

theorem checker_real :
    checker.Real V D σ ζ ↔ Checked V (σ 8) (σ 9) (σ 10) := by
  simp (disch := first | (unfold Clean; omega) | decide) only
    [checker,bounded,bel,Real,graph_real,grows_real,every_real,
      update_self,update_of_ne,Checked,Empty,Mem,not_true_eq_false]

theorem checked_iff (H : HeadData V) :
    Checked V H.omega a v ↔ Domain V a v := by
  rw [domain_iff_local H]
  have fn (g : U) : (∃ n, Mem V n H.omega ∧ GraphOn V a g n) ↔ FunctionTo V a g :=
    ⟨fun ⟨n,num,d,r⟩ => ⟨n,fun b k => H.least.2 b k _ num,d,r⟩,
      fun ⟨n,num,d,r⟩ => ⟨n,num _ H.least.1,d,r⟩⟩
  constructor
  · rintro ⟨q,p,s⟩
    refine ⟨fun g m => (fn _).mp (q g m),p,?_⟩
    intro g m x h
    obtain ⟨u,mu,e⟩ := s _ m _ h
    exact ⟨u,mu,(grows_iff H ((fn _).mp (q g m)) x).mp e⟩
  · rintro ⟨q,p,s⟩
    refine ⟨fun g m => (fn _).mpr (q g m),p,?_⟩
    intro g m x h
    obtain ⟨u,mu,e⟩ := s _ m _ h
    exact ⟨u,mu,(grows_iff H (q g m) x).mpr e⟩

end Bounded

/-- There is no assumption about the existence of preimages of arbitrary
functions in the larger structure. The only preimages used are actual
members of objects from the smaller structure. -/
theorem domain_absolute (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega) (a v : U) :
    Domain V a v ↔ Domain T (e a) (e v) := by
  let ρ : ℕ → U := update (update (fun _ => H.omega) 9 a) 10 v
  have b := Bounded.checker_small.absolute (V := V) (T := T) (D := fun _ => True)
    (E := fun _ => True) (ζ := fun _ _ => False) (θ := fun _ _ => False)
    (σ := ρ) (ρ := e ∘ ρ) e mem down (fun _ => rfl)
  simpa (disch := decide) only [Bounded.checker_real,comp_apply,ρ,update_self,
    update_of_ne,w,Bounded.checked_iff H,Bounded.checked_iff G] using b

#print axioms Bounded.decompose
#print axioms Bounded.prefixes
#print axioms domain_iff_local
#print axioms Bounded.checker_small
#print axioms Bounded.checked_iff
#print axioms domain_absolute

end OmegaY.PTO.Gap.Thin.Val
