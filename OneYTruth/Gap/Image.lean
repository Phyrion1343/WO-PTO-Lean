import OneYTruth.Gap.Head
import OneYTruth.Gap.Pure

/-!
# From definable functional relations to graphs in the head

Replacement is applied once to the formula whose output is the
Kuratowski pair itself. No graph comprehension or choice axiom is
used. The second part reads the actual graph through a transitive
substructure, even when the ambient model is not well-founded.
-/
namespace OmegaY.PTO.Gap.Thin.Image
open OneY.PairPTO.ACA.Second Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop}

theorem ext (M : Head.Model V) {x y : U}
    (h : ∀ z, Mem V z x ↔ Mem V z y) : x = y := by
  have q := M.ext (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
    update_self,update_of_ne] at q
  exact q h

theorem double (M : Head.Model V) (x y : U) : ∃ z, Graph.Double V z x y := by
  have q := M.pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,Mem,Graph.Double,
    update_self,update_of_ne] using q

theorem double_unique (M : Head.Model V) {a b x y : U}
    (h : Graph.Double V a x y) (k : Graph.Double V b x y) : a = b :=
  ext M fun z => (h z).trans (k z).symm

theorem pair (M : Head.Model V) (x y : U) : ∃ z, Graph.Pair V z x y := by
  obtain ⟨s,h⟩ := double M x x
  obtain ⟨d,k⟩ := double M x y
  obtain ⟨z,b⟩ := double M s d
  exact ⟨z,s,d,h,k,b⟩

theorem pair_unique (M : Head.Model V) {a b x y : U}
    (h : Graph.Pair V a x y) (k : Graph.Pair V b x y) : a = b := by
  obtain ⟨s,d,l,r,w⟩ := h
  obtain ⟨s',d',l',r',w'⟩ := k
  obtain rfl := double_unique M l l'
  obtain rfl := double_unique M r r'
  exact double_unique M w w'

/-- Slot 0 is the source number or object, 5 the value, 1 the ordered
pair. Slot 2 will name the source set in the replacement instance. -/
def bundle (p : Formula) : Formula := .ex 5 (.and p (Graph.pair 1 0 5))

theorem bundle_matrix {p : Formula} (h : Matrix false p) : Matrix false (bundle p) :=
  .exists' 5 rfl (.both h (Pure.pair_matrix _ _ _))

theorem bundle_slots {p : Formula} (fresh : ∀ j, p.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j)
    (j : ℕ) (h : (bundle p).free false j) : j = 0 ∨ j = 1 ∨ 6 ≤ j := by
  simp only [bundle,free,forall_const] at h
  rcases h with ⟨n,r|r⟩
  · have := fresh j r
    omega
  · have := Pure.pair_slots _ _ _ _ r
    omega

theorem bundle_real {p : Formula}
    (fresh : ∀ j, p.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j)
    (σ : ℕ → U) (a : U) (R : U → U → Prop)
    (spec : ∀ x y, p.Real V (fun _ => True) (update (update σ 0 x) 5 y)
      (fun _ _ => False) ↔ R x y) (x z : U) :
    (bundle p).Real V (fun _ => True) (update (update (update σ 2 a) 0 x) 1 z)
      (fun _ _ => False) ↔ ∃ y, R x y ∧ Graph.Pair V z x y := by
  simp (disch := decide) only [bundle,Real,Graph.pair_real,update_self,update_of_ne]
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  apply Iff.trans _ (spec x y)
  apply (Ren.identity p).transfer _ (fun _ _ => rfl)
  intro j hj
  rcases fresh j hj with rfl|rfl|l
  · simp
  · simp
  · simp (disch := omega) only [id_eq,update_of_ne]

theorem graph (M : Head.Model V) (p : Formula) (small : Matrix false p)
    (fresh : ∀ j, p.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j) (σ : ℕ → U) (a : U)
    (R : U → U → Prop)
    (spec : ∀ x y, p.Real V (fun _ => True) (update (update σ 0 x) 5 y)
      (fun _ _ => False) ↔ R x y)
    (funct : ∀ x, Mem V x a → ∃ y, ∀ z, R x z ↔ z = y) :
    ∃ f, Graph.OnDomain V f a ∧ ∀ x y, Graph.Entry V f x y ↔ Mem V x a ∧ R x y := by
  have n3 : ¬(bundle p).free false 3 := fun h => by have := bundle_slots fresh 3 h; omega
  have n4 : ¬(bundle p).free false 4 := fun h => by have := bundle_slots fresh 4 h; omega
  have repl := M.replace (bundle p) (bundle_matrix small) n3 n4
    (update σ 2 a) (fun _ _ => False)
  simp only [update_self,bundle_real fresh σ a R spec] at repl
  have unique (x : U) (hx : Mem V x a) :
      ∃ u, ∀ z, (∃ y, R x y ∧ Graph.Pair V z x y) ↔ z = u := by
    obtain ⟨y,e⟩ := funct x hx
    obtain ⟨u,pairing⟩ := pair M x y
    refine ⟨u,fun z => ⟨?_,?_⟩⟩
    · rintro ⟨b,r,q⟩
      obtain rfl := (e b).mp r
      exact pair_unique M q pairing
    · rintro rfl
      exact ⟨_,(e _).mpr rfl,pairing⟩
  obtain ⟨f,hf⟩ := repl unique
  have read (x y : U) : Graph.Entry V f x y ↔ Mem V x a ∧ R x y := by
    constructor
    · rintro ⟨z,m,pz⟩
      obtain ⟨u,h,v,g,t⟩ := (hf z).mp m
      obtain ⟨rfl,rfl⟩ := pz.injective t
      exact ⟨h,g⟩
    · rintro ⟨h,g⟩
      obtain ⟨z,t⟩ := pair M x y
      exact ⟨z,(hf z).mpr ⟨x,h,y,g,t⟩,t⟩
  refine ⟨f,⟨?_,?_⟩,read⟩
  · intro z hz
    obtain ⟨x,h,y,_,t⟩ := (hf z).mp hz
    exact ⟨x,y,h,t⟩
  · intro x hx
    obtain ⟨y,hy⟩ := funct x hx
    exact ⟨y,(read _ _).mpr ⟨hx,(hy y).mpr rfl⟩,
      fun z e => (hy z).mp ((read _ _).mp e).2⟩

theorem double_part (M : HeadData V) (z x y : Old V) :
    Graph.Double (part V) z x y ↔ Graph.Double V z.val x.val y.val := by
  constructor
  · intro h t
    constructor
    · intro m
      exact (h ⟨t,M.closed z.property m⟩).mp m |>.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)

theorem pair_part (M : HeadData V) (z x y : Old V) :
    Graph.Pair (part V) z x y ↔ Graph.Pair V z.val x.val y.val := by
  constructor
  · rintro ⟨s,d,g,h,k⟩
    exact ⟨s.val,d.val,(double_part M _ _ _).mp g,(double_part M _ _ _).mp h,
      (double_part M _ _ _).mp k⟩
  · rintro ⟨s,d,g,h,k⟩
    let a : Old V := ⟨s,M.closed z.property ((k _).mpr (.inl rfl))⟩
    let b : Old V := ⟨d,M.closed z.property ((k _).mpr (.inr rfl))⟩
    exact ⟨a,b,(double_part M a x x).mpr g,(double_part M b x y).mpr h,
      (double_part M z a b).mpr k⟩

theorem entry_part (M : HeadData V) (f x y : Old V) :
    Graph.Entry (part V) f x y ↔ Graph.Entry V f.val x.val y.val := by
  constructor
  · rintro ⟨z,m,h⟩
    exact ⟨z.val,m,(pair_part M z x y).mp h⟩
  · rintro ⟨z,m,h⟩
    let t : Old V := ⟨z,M.closed f.property m⟩
    exact ⟨t,m,(pair_part M t x y).mpr h⟩


/-- Any pair in an old graph has old coordinates, including pairs
decoded in the larger model. -/
theorem old_coords (M : HeadData V) (f : Old V) {x y : U}
    (h : Graph.Entry V f.val x y) : V 9 x x ∧ V 9 y y := by
  obtain ⟨z,m,p⟩ := h
  have zOld := M.closed f.property m
  obtain ⟨s,ms,mx⟩ := p.coords.mpr (.inl (rfl : x = x))
  obtain ⟨d,md,my⟩ := p.coords.mpr (.inr (rfl : y = y))
  exact ⟨M.closed (M.closed zOld ms) mx,M.closed (M.closed zOld md) my⟩

theorem onDomain_part (M : HeadData V) (f a : Old V) :
    Graph.OnDomain (part V) f a ↔ Graph.OnDomain V f.val a.val := by
  constructor
  · rintro ⟨clean,total⟩
    constructor
    · intro z m
      let t : Old V := ⟨z,M.closed f.property m⟩
      obtain ⟨x,y,h,p⟩ := clean t m
      exact ⟨x.val,y.val,h,(pair_part M _ _ _).mp p⟩
    · intro x h
      let t : Old V := ⟨x,M.closed a.property h⟩
      obtain ⟨y,e,k⟩ := total t h
      refine ⟨y.val,(entry_part M f t y).mp e,fun z p => ?_⟩
      let u : Old V := ⟨z,(old_coords M f p).2⟩
      exact congrArg Subtype.val (k u ((entry_part M f t u).mpr p))
  · rintro ⟨clean,total⟩
    constructor
    · intro z m
      obtain ⟨x,y,h,p⟩ := clean z.val m
      have co := old_coords M f (x := x) (y := y) ⟨z.val,m,p⟩
      exact ⟨⟨x,co.1⟩,⟨y,co.2⟩,h,(pair_part M z ⟨x,co.1⟩ ⟨y,co.2⟩).mpr p⟩
    · intro x h
      obtain ⟨y,e,k⟩ := total x.val h
      let t : Old V := ⟨y,(old_coords M f e).2⟩
      exact ⟨t,(entry_part M f x t).mpr e,
        fun z p => Subtype.ext (k z.val ((entry_part M f x z).mp p))⟩

#print axioms onDomain_part
#print axioms bundle_real
#print axioms graph
#print axioms entry_part
end OmegaY.PTO.Gap.Thin.Image
