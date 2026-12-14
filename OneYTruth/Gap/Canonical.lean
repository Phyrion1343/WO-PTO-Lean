import OneYTruth.Gap.Chart

/-!
# Canonical chart of the ordinal height of a thin head

The order on internal ordinals is membership, including in a nonstandard
model. Trichotomy uses only two bounded separations followed by set
regularity. The argument for the natural numbers uses two instances of
the least inductive set principle.
-/
namespace OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second Formula Function Reduct

variable {U : Type} {V : ℕ → U → U → Prop} (M : HeadData V)

private theorem pair_of (h : Valid V (fun _ => True) pairAx) (x y : U) :
    ∃ z, ∀ t, Mem V t z ↔ t = x ∨ t = y := by
  have q := h (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,Mem,
    update_self,update_of_ne] using q

private theorem union_of (h : Valid V (fun _ => True) unionAx) (x : U) :
    ∃ z, ∀ t, Mem V t z ↔ ∃ u, Mem V u x ∧ Mem V t u := by
  have q := h (fun _ => x) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,Mem,
    update_self,update_of_ne] using q

include M

theorem regular (a : U) (ne : ∃ x, Mem V x a) :
    ∃ x, Mem V x a ∧ ∀ y, Mem V y x → ¬Mem V y a := by
  have q := M.base _ .reg (fun _ => a) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne] at q
  exact q ne

theorem irreflexive (x : U) : ¬ Mem V x x := by
  obtain ⟨s,e⟩ := pair_of (M.base _ .pair) x x
  have m := (e x).mpr (.inl rfl)
  obtain ⟨y,h,p⟩ := regular M s ⟨x,m⟩
  obtain rfl := ((e y).mp h).elim id id
  exact fun t => p _ t h

theorem ext (x y : U) (same : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  have q := M.base _ .ext (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [extensional,Real,real_imp,real_all,real_iffF,bel,
    update_self,update_of_ne] at q
  exact q same

/-- Internal successor obtained by the head's own pairing and union. -/
theorem successor (x : Old V) :
    ∃ y : Old V, ∀ z, Mem (part V) z y ↔ Mem (part V) z x ∨ z = x := by
  obtain ⟨s,one⟩ := pair_of M.model.pair x x
  obtain ⟨d,two⟩ := pair_of M.model.pair x s
  obtain ⟨y,un⟩ := union_of M.model.union d
  refine ⟨y,fun z => ?_⟩
  rw [un]
  constructor
  · rintro ⟨u,l,h⟩
    rcases (two _).mp l with rfl|rfl
    · exact .inl h
    · exact .inr (((one _).mp h).elim id id)
  · rintro (l|rfl)
    · exact ⟨_,(two _).mpr (.inl rfl),l⟩
    · exact ⟨_,(two _).mpr (.inr rfl),(one _).mpr (.inl rfl)⟩

omit M in
theorem trans_succ {x y : U} (a : Head.Trans V x)
    (e : ∀ z, Mem V z y ↔ Mem V z x ∨ z = x) : Head.Trans V y := by
  intro z l t p
  apply (e t).mpr
  rcases (e z).mp l with h|rfl
  · exact .inl (a z h t p)
  · exact .inl p

omit M in
theorem ord_succ {x y : U} (a : Head.Ord V x)
    (e : ∀ z, Mem V z y ↔ Mem V z x ∨ z = x) : Head.Ord V y := by
  refine ⟨trans_succ a.1 e,fun z l => ?_⟩
  rcases (e z).mp l with h|rfl
  · exact a.2 _ h
  · exact a.1

theorem limit (x : U) (l : Mem V x M.height) :
    ∃ y, Mem V y M.height ∧ Mem V x y := by
  let u : Old V := ⟨x,((M.ordinals _).mp l).1⟩
  obtain ⟨v,e⟩ := successor M u
  exact ⟨v.val,(M.height_iff v).mpr (ord_succ ((M.height_iff u).mp l) e),
    (e u).mpr (.inr rfl)⟩

/-- Use bounded separation with the bound at slot 1. -/
theorem separate (p : Formula) (small : Matrix true p) (fresh : ¬p.free false 2)
    (σ : ℕ → U) : ∃ a, ∀ x, Mem V x a ↔ Mem V x (σ 1) ∧
      p.Real V (fun _ => True) (update σ 0 x) (fun _ _ => False) :=
  (real_select fresh).mp (M.base _ (.sep small fresh) σ (fun _ _ => False) (fun _ => trivial))

theorem minimum (p : Formula) (small : Matrix true p) (fresh : ¬p.free false 2)
    (σ : ℕ → U) (P : U → Prop)
    (read : ∀ x, p.Real V (fun _ => True) (update σ 0 x) (fun _ _ => False) ↔ P x)
    (ne : ∃ x, Mem V x (σ 1) ∧ P x) :
    ∃ x, Mem V x (σ 1) ∧ P x ∧ ∀ y, Mem V y x → Mem V y (σ 1) → ¬ P y := by
  obtain ⟨a,h⟩ := separate M p small fresh σ
  have e (x : U) := (h x).trans (and_congr Iff.rfl (read x))
  obtain ⟨x,m⟩ := ne
  obtain ⟨v,l,t⟩ := regular M a ⟨x,(e _).mpr m⟩
  exact ⟨v,((e _).mp l).1,((e _).mp l).2,fun y hy my py => t y hy ((e _).mpr ⟨my,py⟩)⟩


/-- The ordinal test at the least inductive set does not need induction
over external predicates. Both defining predicates have bounded syntax. -/
theorem omega_sub : Head.Trans V M.omega := by
  let p := (bounded 3 0 (.neg (bel 3 1))).neg
  have h : Matrix true p := .neg (.bd _ _ (by decide) (.neg (.mem _ _)))
  have f : ¬ p.free false 2 := by simp [p,bounded,bel,free]
  obtain ⟨s,l⟩ := separate M p h f (fun _ => M.omega)
  have test (x : U) : Mem V x s ↔
      Mem V x M.omega ∧ ∀ y, Mem V y x → Mem V y M.omega := by
    rw [l]
    simp (disch := decide) only [p,bounded,Real,bel,Mem,update_self,update_of_ne,
      not_exists,not_and,not_not]
  have ind : Head.Inductive V s := by
    obtain ⟨x,m,empty⟩ := M.least.1.1
    refine ⟨⟨x,(test x).mpr ⟨m,fun y r => (empty y r).elim⟩,empty⟩,?_⟩
    intro u hu
    obtain ⟨a,b⟩ := (test u).mp hu
    obtain ⟨v,t,e⟩ := M.least.1.2 u a
    refine ⟨v,(test v).mpr ⟨t,fun y r => ?_⟩,e⟩
    rcases (e y).mp r with p|rfl
    · exact b y p
    · exact a
  exact fun x hx => ((test x).mp (M.least.2 s ind x hx)).2

theorem omega_ord : Head.Ord V M.omega := by
  let p := (bounded 3 0 (bounded 4 3 (.neg (bel 4 0)))).neg
  have h : Matrix true p := .neg (.bd _ _ (by decide)
    (.bd _ _ (by decide) (.neg (.mem _ _))))
  have f : ¬ p.free false 2 := by simp [p,bounded,bel,free]
  obtain ⟨s,l⟩ := separate M p h f (fun _ => M.omega)
  have test (x : U) : Mem V x s ↔ Mem V x M.omega ∧ Head.Trans V x := by
    rw [l]
    simp (disch := decide) only [p,bounded,Real,bel,Mem,Head.Trans,update_self,update_of_ne,
      not_exists,not_and,not_not]
  have ind : Head.Inductive V s := by
    obtain ⟨x,m,empty⟩ := M.least.1.1
    refine ⟨⟨x,(test x).mpr ⟨m,fun y r => (empty y r).elim⟩,empty⟩,?_⟩
    intro u hu
    obtain ⟨a,b⟩ := (test u).mp hu
    obtain ⟨v,t,e⟩ := M.least.1.2 u a
    exact ⟨v,(test v).mpr ⟨t,trans_succ b e⟩,e⟩
  exact ⟨omega_sub M,fun x hx => ((test x).mp (M.least.2 s ind x hx)).2⟩

theorem omega_below : Mem V M.omega M.height :=
  (M.ordinals _).mpr ⟨M.shared,omega_ord M⟩

def Incomp (V : ℕ → U → U → Prop) (x y : U) :=
  ¬ Mem V x y ∧ x ≠ y ∧ ¬ Mem V y x

def incomparable (x y : ℕ) : Formula :=
  .and (.neg (bel x y)) (.and (.neg (.eq x y)) (.neg (bel y x)))

omit M in
theorem inc_small (x y : ℕ) : Matrix true (incomparable x y) :=
  .both (.neg (.mem _ _)) (.both (.neg (.eq _ _)) (.neg (.mem _ _)))

omit M in
private theorem lower {x y z : U} (ord : Head.Trans V x)
    (bad : Incomp V x y) (l : Mem V z x) (no : ¬Incomp V z y) : Mem V z y := by
  by_contra e
  exact no ⟨e,fun h => bad.2.2 (h ▸ l),fun t => bad.2.2 (ord z l y t)⟩

/-- A hypothetical incomparable pair has an internally least first
component, then an internally least second component. The two sets
must have exactly the same elements. -/
theorem trichotomy {x y : U} (hx : Mem V x M.height) (hy : Mem V y M.height)
    (l : ¬ Mem V x y) (r : ¬ Mem V y x) : x = y := by
  by_contra ne
  let p := bounded 3 1 (incomparable 0 3)
  have sm : Matrix true p := .bd _ _ (by decide) (inc_small _ _)
  have fr : ¬ p.free false 2 := by simp [p,bounded,incomparable,bel,free]
  let bad := fun i => ∃ j, Mem V j M.height ∧ Incomp V i j
  have read (i : U) : p.Real V (fun _ => True) (update (fun _ => M.height) 0 i)
      (fun _ _ => False) ↔ bad i := by
    simp (disch := decide) only [p,bad,Incomp,incomparable,bounded,bel,Real,Mem,Ne,
      update_self,update_of_ne]
  obtain ⟨a,ha,err,ma⟩ := minimum M p sm fr (fun _ => M.height) bad read
    ⟨x,hx,y,hy,l,ne,r⟩
  let σ := update (fun _ : ℕ => M.height) 3 a
  have fresh : ¬ (incomparable 3 0).free false 2 := by simp [incomparable,bel,free]
  have spec (j : U) : (incomparable 3 0).Real V (fun _ => True) (update σ 0 j)
      (fun _ _ => False) ↔ Incomp V a j := by
    simp (disch := decide) only [σ,Incomp,incomparable,bel,Real,Mem,Ne,update_self,update_of_ne]
  obtain ⟨b,hb,e,mb⟩ := minimum M _ (inc_small _ _) fresh σ (Incomp V a) spec
    (by simpa [σ] using err)
  have l' : Mem V b M.height := by simpa [σ] using hb
  have eq : a = b := by
    apply ext M
    intro z
    constructor
    · intro m
      exact lower (M.height_ord.2 a ha) e m (fun t =>
        ma z m (M.height_ord.1 a ha z m) ⟨b,l',t⟩)
    · intro m
      have small : Mem V z (σ 1) := M.height_ord.1 b hb z m
      exact lower (M.height_ord.2 b l') ⟨e.2.2,Ne.symm e.2.1,e.1⟩ m
        (fun t => mb z m small ⟨t.2.2,Ne.symm t.2.1,t.1⟩)
  exact e.2.1 eq


noncomputable section

/-- The old ordinals, together with the single additional height object. -/
def Axis (M : HeadData V) := {z : U // Mem V z M.height ∨ z = M.height}

namespace Axis
variable {M}

def val (x : Axis M) : U := Subtype.val x

theorem prop (x : Axis M) : Mem V x.val M.height ∨ x.val = M.height := x.property

theorem ord (x : Axis M) : Head.Ord V x.val := by
  rcases x.prop with h|h
  · exact ((M.ordinals _).mp h).2
  · rw [h]
    exact M.height_ord

theorem injective : Function.Injective (val (M:=M)) := fun _ _ e => Subtype.ext e

theorem strict : IsStrictTotalOrder (Axis M) (fun x y => Mem V x.val y.val) where
  irrefl x := irreflexive M x.val
  trans x y z p q := z.ord.1 _ q _ p
  trichotomous x y l r := by
    apply injective
    rcases x.prop with hx|hx
    · rcases y.prop with hy|hy
      · exact trichotomy M hx hy l r
      · exact (l (hy.symm ▸ hx)).elim
    · rcases y.prop with hy|hy
      · exact (r (hx.symm ▸ hy)).elim
      · exact hx.trans hy.symm

instance : LinearOrder (Axis M) := by
  classical
  letI := strict (M:=M)
  exact linearOrderOfSTO (fun x y : Axis M => Mem V x.val y.val)

theorem lt_iff (x y : Axis M) : x < y ↔ Mem V x.val y.val := Iff.rfl

end Axis

def a : Axis M := (⟨M.height,.inr rfl⟩ : {z : U // Mem V z M.height ∨ z = M.height})

def γ : Axis M := (⟨M.omega,.inl (omega_below M)⟩ : {z : U // Mem V z M.height ∨ z = M.height})

theorem gamma_lt : γ M < a M := omega_below M

theorem le_height (x : Axis M) : x ≤ a M := by
  rcases x.prop with h|h
  · exact (show x < a M from h).le
  · exact le_of_eq (Axis.injective h)

def chart : Chart M (a M) where
  loc := Axis.val
  old := by
    intro z
    constructor
    · intro m
      exact ⟨(⟨z,.inl m⟩ : {z : U // Mem V z M.height ∨ z = M.height}),m,rfl⟩
    · rintro ⟨x,l,rfl⟩
      exact l
  order := fun _ _ _ _ => Iff.rfl
  lim := by
    intro x l
    obtain ⟨y,p,q⟩ := limit M x.val l
    exact ⟨(⟨y,.inl p⟩ : {z : U // Mem V z M.height ∨ z = M.height}),p,q⟩

def number (n : Num V) : Axis M :=
  (⟨n.val,.inl (M.height_ord.1 _ (omega_below M) _ ((M.numbers _).mp n.property))⟩ :
    {z : U // Mem V z M.height ∨ z = M.height})

theorem number_lt (n : Num V) : number M n < γ M :=
  (M.numbers _).mp n.property

theorem number_inj : Function.Injective (number M) :=
  fun _ _ e => Subtype.ext (congrArg Axis.val e)

@[instance_reducible] def numOrder : LinearOrder (Num V) := LinearOrder.lift' (number M) (number_inj M)

theorem num_lt (i j : Num V) :
    letI := numOrder M
    i < j ↔ Mem V i.val j.val := Iff.rfl

def natIso :
    letI := numOrder M
    Num V ≃o Set.Iio (γ M) := by
  letI := numOrder M
  let f : Num V → Set.Iio (γ M) := fun i => ⟨number M i,number_lt M i⟩
  have inc : StrictMono f := fun _ _ l => l
  apply inc.orderIsoOfSurjective f
  intro x
  exact ⟨⟨x.val.val,(M.numbers _).mpr x.property⟩,Subtype.ext (Axis.injective rfl)⟩

theorem natIso_val (i : Num V) : (natIso M i).val.val = i.val := rfl

theorem loc_gamma : (chart M).loc (γ M) = M.omega := rfl
theorem loc_height : (chart M).loc (a M) = M.height := rfl

theorem old_iff (x : Axis M) : x < a M ↔ Mem V x.val M.height := Iff.rfl

theorem isNat_iff (x : Axis M) : x < γ M ↔ NatObj V x.val := (M.numbers _).symm

theorem old_as_axis (x : U) (h : Mem V x M.height) :
    ∃! z : Axis M, z < a M ∧ (chart M).loc z = x := by
  obtain ⟨z,l,e⟩ := ((chart M).old _).mp h
  exact ⟨z,⟨l,e⟩,fun y p => Axis.injective (p.2.trans e.symm)⟩

theorem natural_le {x : Axis M} (l : x < γ M) :
    ∃! i : Num V, number M i = x := by
  letI := numOrder M
  obtain ⟨i,hi⟩ := (natIso M).surjective ⟨x,l⟩
  have eq : number M i = x := congrArg Subtype.val hi
  exact ⟨i,eq,fun j hj => number_inj M (hj.trans eq.symm)⟩

theorem realized {k r : ℕ}
    (no : Valid V (fun _ => True) noEnumAx)
    (S : letI := numOrder M; InternalHull.Syntax (Num V) (Axis M) k (r+1))
    (R : InternalHull.Rel k (r+1) (Axis M))
    (A : letI := numOrder M; Chart.Searches (chart M) S R)
    (d : letI := numOrder M; Chart.Displays (chart M) S R (γ M)) :
    Reduct.Codes V k r := by
  letI := numOrder M
  exact (chart M).codes (M.noEnum_iff.mp no) A (gamma_lt M) d

#print axioms realized
#print axioms trichotomy
#print axioms limit
#print axioms omega_below
#print axioms chart
#print axioms natIso

end
end OmegaY.PTO.Gap.Thin.Canonical
