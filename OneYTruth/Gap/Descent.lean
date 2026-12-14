import OneYTruth.ACA.Strong

/-!
# Internal descending sequences and induction on the declared domain

The WO convention on page 1 of the Gap manuscript uses linearity and
absence of a set coding a descending function. Here the set is one
Henkin real, the graph of the function on the model's own numbers.
No enumeration of a nonstandard number domain by standard naturals
is used. The least-witness construction and coded history induction
come from ACA.GeoChoice.
-/
namespace OmegaY.PTO.Gap.Descent
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA
open OneY.PairPTO.ACA.Second Second.Formula Geo
open Nat.Partrec (Code)

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {ρ : Nat → N} {η : Nat → N → Prop}

/-- A domain code is tested on the diagonal. With no domain code the
presentation uses all numbers, as in Calibration.Presentation. -/
def domain (d : Option Nat) (x : Nat) : Formula :=
  match d with
  | none => .eq x x
  | some s => .rel s x x

def inside (W : Nat → N → N → Prop) (d : Option Nat) (x : N) : Prop :=
  match d with
  | none => True
  | some s => W s x x

theorem domain_real (d : Option Nat) (x : Nat) :
    (domain d x).Real W D ρ η ↔ inside W d (ρ x) := by
  cases d <;> simp [domain,inside,Real]

def edge (d : Option Nat) (r x y : Nat) : Formula :=
  .and (domain d x) (.and (domain d y) (.rel r x y))

def restrict (W : Nat → N → N → Prop) (d : Option Nat) (r : Nat) (x y : N) : Prop :=
  inside W d x ∧ inside W d y ∧ W r x y

theorem edge_real (d : Option Nat) (r x y : Nat) :
    (edge d r x y).Real W D ρ η ↔ restrict W d r (ρ x) (ρ y) := by
  simp only [edge,Real,domain_real,restrict]

/-- The graph is set variable 0. Its number variables are chosen from
0,...,3. Variable 4 is local to the decoding operation. -/
def entry (i x : Nat) : Formula :=
  .ex 4 (.and (.mem 4 0) (.and (.rel Raw.fstIndex 4 i) (.rel Raw.sndIndex 4 x)))

def At (W : Nat → N → N → Prop) (A : N → Prop) (i x : N) : Prop :=
  ∃ z, A z ∧ W Raw.fstIndex z i ∧ W Raw.sndIndex z x

theorem entry_real (i x : Nat) (hi : i ≠ 4) (hx : x ≠ 4) :
    (entry i x).Real W D ρ η ↔ At W (η 0) (ρ i) (ρ x) := by
  simp only [entry,Real,At,Function.update_self,Function.update_of_ne hi,Function.update_of_ne hx]

/-- For each internal i there is a unique value x. At the successor
index the value y satisfies the strict domain-restricted comparison
with x. The same graph witnesses all these assertions. -/
def descending (d : Option Nat) (r : Nat) : Formula :=
  .exSet 0 (all 0 (.ex 1 (.and (entry 0 1) (.and
    (all 2 (.imp (entry 0 2) (.eq 1 2)))
    (.ex 2 (.ex 3 (.and (.rel Raw.succIndex 0 2) (.and (entry 2 3) (edge d r 3 1)))))))))

def Path (W : Nat → N → N → Prop) (L : N → N → Prop) (A : N → Prop) : Prop :=
  ∀ i, ∃ x, At W A i x ∧ (∀ y, At W A i y → x = y) ∧
    ∃ j y, W Raw.succIndex i j ∧ At W A j y ∧ L y x

theorem descending_real (d : Option Nat) (r : Nat) :
    (descending d r).Real W D ρ η ↔ ∃ A, D A ∧ Path W (restrict W d r) A := by
  simp (disch := decide) only [descending,Path,Real,real_all,real_imp,entry_real,edge_real,
    Function.update_self,Function.update_of_ne]

def induction (d : Option Nat) (r : Nat) : Formula :=
  .allSet 0 (.imp
    (all 0 (.imp (all 1 (.imp (edge d r 1 0) (.mem 1 0))) (.mem 0 0)))
    (all 0 (.mem 0 0)))

theorem induction_real (d : Option Nat) (r : Nat) :
    (induction d r).Real W D ρ η ↔ Induct D (restrict W d r) := by
  simp (disch := decide) only [induction,Induct,Real,real_allSet,real_all,real_imp,edge_real,
    Function.update_self,Function.update_of_ne]

section Internal
variable [LinearOrder N] [Zero N] (R : RawModel W)

theorem read (A : N → Prop) (i x : N) :
    At W A i x ↔ A (R.M.pair i x) := by
  rw [← R.p]
  simp only [At,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨z,h,rfl,rfl⟩
    rwa [R.pair_unpair]
  · exact fun h => ⟨_,h,(R.left_pair _ _).symm,(R.right_pair _ _).symm⟩

theorem admissible (d : Option Nat) (r : Nat) : Bin R.M (restrict W d r) := by
  have dom {f} (hf : Fn R.M f) : Ad R.M (fun i => inside W d (f i)) := by
    cases d with
    | none => exact (hf.eq hf).of_eq fun _ => by simp [inside]
    | some s => exact R.relation s hf hf
  intro f g hf hg
  exact (dom hf).and ((dom hg).and (R.relation r hf hg))

/-- Push any internal total function back to an admitted unary set. -/
theorem graph {f : N → N} (hf : Fn R.M f) {L : N → N → Prop}
    (decr : ∀ i, L (f (R.M.S i)) (f i)) : ∃ A, Ad R.M A ∧ Path W L A := by
  let A := fun z => f (R.M.left z) = R.M.right z
  have elem (i x : N) : At W A i x ↔ f i = x := by
    rw [read R]
    simp only [A,R.M.fst,R.M.snd]
  refine ⟨A,(hf.comp R.M.left_fn).eq R.M.right_fn,fun i =>
    ⟨f i,(elem i _).mpr rfl,fun x => (elem i x).mp,_,_,?_,(elem _ _).mpr rfl,decr i⟩⟩
  rw [R.succ_graph,R.s]

/-- Induction excludes a coded descent via the complement of its range.
This direction does not require a choice of graph representatives. -/
theorem avoids {L : N → N → Prop} (ti : TI R.M L) {A : N → Prop}
    (a : Ad R.M A) (path : Path W L A) : False := by
  have ran : Ad R.M (fun x => ∃ i, At W A i x) := by
    apply R.M.ex (p := fun x i => At W A i x)
    intro f g hf hg
    exact (a.subst (hg.pair hf)).of_eq fun i => (read R _ _ _).symm
  have avoid := ti _ ran.neg (by
    rintro x hyp ⟨i,xi⟩
    obtain ⟨v,_,uniq,j,y,_,yj,step⟩ := path i
    exact hyp y ((uniq x xi) ▸ step) ⟨j,yj⟩)
  obtain ⟨x,u,_⟩ := path 0
  exact avoid x ⟨0,u⟩

end Internal

/-- In a Henkin model use the principal part generated by *the given*
counterexample. In the forward argument that set is the failed
induction predicate. In the reverse argument it is the graph itself.
Each new graph or range belongs to the original model by arithmetic
comprehension. No closure of D under arbitrary external functions is used. -/
theorem descent_iff [Nonempty N] (m : ModelOf paBase W D) (d : Option Nat) (r : Nat) :
    (descending d r).neg.Real W D ρ η ↔ Induct D (restrict W d r) := by
  rw [Real,descending_real]
  obtain ⟨O,ord,z,s,p,_⟩ := m.pa
  constructor
  · intro no A hA prog
    obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s p (m.ti_with hA)
    have well : WO R.M (restrict W d r) := by
      rintro ⟨f,hf,step⟩
      obtain ⟨B,hB,path⟩ := graph R hf step
      rw [Ad,eq] at hB
      exact no ⟨B,m.closed hA hB,path⟩
    have a : Ad R.M A := by
      rw [Ad,eq]
      exact Definable.predicate W A
    exact well.ti (admissible R d r) A a prog
  · rintro ti ⟨A,hA,path⟩
    obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s p (m.ti_with hA)
    have small : TI R.M (restrict W d r) := by
      intro B hB
      rw [Ad,eq] at hB
      exact ti B (m.closed hA hB)
    have a : Ad R.M A := by
      rw [Ad,eq]
      exact Definable.predicate W A
    exact avoids R small a path

/-- Restricting comparisons to the domain makes all outside numbers
isolated. Induction for the resulting relation is genuinely induction
on the declared domain. -/
def OnDomain (W : Nat → N → N → Prop) (D : (N → Prop) → Prop)
    (d : Option Nat) (r : Nat) : Prop :=
  ∀ P, D P →
    (∀ x, inside W d x → (∀ y, inside W d y → W r y x → P y) → P x) →
    ∀ x, inside W d x → P x

theorem restrict_iff [Nonempty N] (m : ModelOf paBase W D) (d : Option Nat) (r : Nat) :
    Induct D (restrict W d r) ↔ OnDomain W D d r := by
  constructor
  · intro h P hp prog
    obtain ⟨O,ord,z,s,p,_⟩ := m.pa
    obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s p (m.ti_with hp)
    have dom : Ad R.M (inside W d) := by
      cases d with
      | none => exact (R.M.idFn.eq R.M.idFn).of_eq fun _ => by simp [inside]
      | some i => exact R.relation i R.M.idFn R.M.idFn
    have a : Ad R.M P := by
      rw [Ad,eq]
      exact Definable.predicate W P
    have good := dom.imp a
    rw [Ad,eq] at good
    exact h _ (m.closed hp good) (fun x pre hx =>
      prog x hx fun y hy lt => pre y ⟨hy,hx,lt⟩ hy)
  · intro h P hp prog x
    by_cases ok : inside W d x
    · exact h P hp (fun a _ pre => prog a fun b lt => pre b lt.1 lt.2.2) x ok
    · exact prog x fun _ lt => (ok lt.2.1).elim

theorem domain_iff [Nonempty N] (m : ModelOf paBase W D) (d : Option Nat) (r : Nat) :
    (descending d r).neg.Real W D ρ η ↔ OnDomain W D d r :=
  (descent_iff m d r).trans (restrict_iff m d r)

def noDesc (r : Nat) : Formula := .neg (descending none r)
def paperWO (c : Code) : Formula := .and (linearOn (indexOf c)) (noDesc (indexOf c))

theorem noDesc_real [Nonempty N] (m : ModelOf paBase W D) (r : Nat) :
    (noDesc r).Real W D ρ η ↔ Induct D (W r) := by
  have eq : restrict W none r = W r := by funext x y; simp [restrict,inside]
  rw [noDesc,descent_iff m,eq]

theorem paperWO_real [Nonempty N] (m : ModelOf paBase W D) (c : Code) :
    (paperWO c).Real W D ρ η ↔
      IsStrictTotalOrder N (W (indexOf c)) ∧ Induct D (W (indexOf c)) := by
  rw [paperWO,Real,noDesc_real m]
  apply and_congr_left
  intro _
  simp [linearOn,Real]
  exact ⟨fun h => {irrefl := h.1,trans := h.2.1,trichotomous := h.2.2},
    fun h => ⟨h.irrefl,h.trans,h.trichotomous⟩⟩

/-- Completeness gives object-calculus equivalences at each fixed
relation symbol. The additional linearity and Boolean-totality conjuncts
are kept separate from this conversion. -/
theorem equivalence (d : Option Nat) (r : Nat) :
    Derives aca₀ ∅ (.and (.imp (.neg (descending d r)) (induction d r))
      (.imp (induction d r) (.neg (descending d r)))) := by
  apply complete
  intro N _ W D non base _ ρ η _
  have m : ModelOf paBase W D := ⟨non,base⟩
  rw [Real,real_imp,real_imp,induction_real,descent_iff m]
  exact ⟨id,id⟩

theorem strong_paper (c : Code) : Derives strongBase {strongWO c} (paperWO c) := by
  apply complete
  intro N _ W D non base hyp ρ η hη
  have m : ModelOf paBase W D := ⟨non,base⟩
  have p := hyp _ (Set.mem_singleton _) ρ η hη
  change (strongWO c).Real W D ρ η at p
  exact ⟨p.2.1,(noDesc_real m _).mpr ((real_inductionOn _ _ _).mp p.2.2)⟩

theorem paper_induction (c : Code) : Derives aca₀ {paperWO c} (wo c) := by
  apply complete
  intro N _ W D non base hyp ρ η hη
  have m : ModelOf paBase W D := ⟨non,base⟩
  have p := hyp _ (Set.mem_singleton _) ρ η hη
  change (paperWO c).Real W D ρ η at p
  exact (real_inductionOn _ _ _).mpr ((noDesc_real m _).mp p.2)

/-- Exact same index when retaining the Boolean-output conjunct. -/
theorem strong_iff (c : Code) (Γ : Set Formula) :
    Derives strongBase Γ (strongWO c) ↔
      Derives strongBase Γ (.and (boolean c) (paperWO c)) := by
  constructor
  · intro proof
    apply complete
    intro N _ W D non base hyp ρ η hη
    have m : ModelOf paBase W D := ⟨non,base⟩
    have p := sound proof base hyp ρ η hη
    exact ⟨p.1,p.2.1,(noDesc_real m _).mpr ((real_inductionOn _ _ _).mp p.2.2)⟩
  · intro proof
    apply complete
    intro N _ W D non base hyp ρ η hη
    have m : ModelOf paBase W D := ⟨non,base⟩
    have p := sound proof base hyp ρ η hη
    exact ⟨p.1,p.2.1,(real_inductionOn _ _ _).mpr ((noDesc_real m _).mp p.2.2)⟩

/-- Explicit declared-domain version, leaving all comparisons involving
outside elements uninterpreted. -/
def linearWithin (d : Option Nat) (r : Nat) : Formula :=
  .and (all 0 (.neg (edge d r 0 0)))
    (.and (all 0 (all 1 (all 2
      (.imp (edge d r 0 1) (.imp (edge d r 1 2) (.rel r 0 2))))))
      (all 0 (all 1 (.imp (domain d 0) (.imp (domain d 1)
        (.imp (.neg (.rel r 0 1)) (.imp (.neg (.rel r 1 0)) (.eq 0 1))))))))

def declaredWO (d : Option Nat) (r : Nat) : Formula :=
  .and (linearWithin d r) (.neg (descending d r))

theorem declared_real [Nonempty N] (m : ModelOf paBase W D) (d : Option Nat) (r : Nat) :
    (declaredWO d r).Real W D ρ η ↔
      IsStrictTotalOrder {x // inside W d x} (fun x y => W r x.val y.val) ∧
      OnDomain W D d r := by
  rw [declaredWO,Real,domain_iff m]
  refine and_congr ?_ Iff.rfl
  simp (disch := decide) only [linearWithin,Real,real_all,real_imp,domain_real,edge_real,
    Function.update_self,Function.update_of_ne]
  constructor
  · rintro ⟨irr,tr,tri⟩
    exact {irrefl := fun x u => irr x.val ⟨x.property,x.property,u⟩
           trans := fun x y z u v =>
             tr x.val y.val z.val ⟨x.property,y.property,u⟩ ⟨y.property,z.property,v⟩
           trichotomous := fun x y u v =>
             Subtype.ext (tri x.val y.val x.property y.property u v)}
  · intro h
    refine ⟨fun x u => h.irrefl ⟨x,u.1⟩ u.2.2,?_,?_⟩
    · intro x y z u v
      exact h.trans ⟨x,u.1⟩ ⟨y,v.1⟩ ⟨z,v.2.1⟩ u.2.2 v.2.2
    · intro x y hx hy u v
      exact congrArg Subtype.val (h.trichotomous ⟨x,hx⟩ ⟨y,hy⟩ u v)

theorem paperWO_closed (c : Code) (b : Bool) (i : Nat) : ¬ (paperWO c).free b i := by
  cases b <;> simp [paperWO,linearOn,noDesc,descending,entry,edge,domain,all,imp,free]
  omega

theorem paper_of_proven {Γ : Set Formula} {P : Presentation} (p : Proven strongBase Γ P) :
    Derives strongBase Γ (paperWO P.index) :=
  (strong_paper P.index).single_cut p

#print axioms declared_real
#print axioms paperWO_closed
#print axioms paper_of_proven
#print axioms graph
#print axioms avoids
#print axioms domain_iff
#print axioms equivalence
#print axioms strong_paper
#print axioms paper_induction
#print axioms strong_iff

end OmegaY.PTO.Gap.Descent
