import OneYTruth.Gap.Outer
import OneYTruth.Gap.Graph

/-!
# Reading the boundary and the head axiom schemes

The ordinal test is the first-order test for transitive sets of transitive
sets. Ordinals and natural numbers are internal. There is no global
well-foundedness or standardness assumption. The HC and Choice sentences
are separate additions and do not enter the boundary equivalence.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Function Formula

variable {U : Type} {V : ℕ → U → U → Prop} {p : Formula}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

namespace Head

def Named (V : ℕ → U → U → Prop) (r : ℕ) (a : U) :=
  ∀ x, V r x x ↔ x = a

def Trans (V : ℕ → U → U → Prop) (a : U) :=
  ∀ x, Mem V x a → ∀ y, Mem V y x → Mem V y a

def Ord (V : ℕ → U → U → Prop) (a : U) :=
  Trans V a ∧ ∀ x, Mem V x a → Trans V x

def Inductive (V : ℕ → U → U → Prop) (a : U) :=
  (∃ x, Mem V x a ∧ ∀ y, ¬ Mem V y x) ∧
  (∀ x, Mem V x a → ∃ y, Mem V y a ∧ ∀ z, Mem V z y ↔ Mem V z x ∨ z = x)

def Omega (V : ℕ → U → U → Prop) (w : U) :=
  Inductive V w ∧ ∀ a, Inductive V a → ∀ x, Mem V x w → Mem V x a

theorem name_real (r : ℕ) :
    (nameAx r).Real V D σ ζ ↔ ∃ a, Named V r a := by
  simp (disch := decide) only [nameAx,Real,real_all,real_iffF,tag,update_self,
    update_of_ne,Named]

theorem trans_real (x : ℕ) (a : x ≠ 10) (b : x ≠ 11) :
    (transSet x).Real V D σ ζ ↔ Trans V (σ x) := by
  simp (disch := omega) only [transSet,Real,real_all,real_imp,bel,Mem,Trans,
    update_self,update_of_ne]

theorem ord_real (x : ℕ) (a : x ≠ 10) (b : x ≠ 11) (c : x ≠ 12) :
    (ordSet x).Real V D σ ζ ↔ Ord V (σ x) := by
  simp (disch := omega) only [ordSet,Real,real_all,real_imp,trans_real,bel,Mem,Ord,
    update_self,update_of_ne]

theorem inductive_real (x : ℕ) (a : x ≠ 10) (b : x ≠ 11) :
    (inductiveSet x).Real V D σ ζ ↔ Inductive V (σ x) := by
  simp (disch := omega) only [inductiveSet,bounded,Real,real_all,real_imp,real_iffF,
    real_alt,bel,Mem,Inductive,update_self,update_of_ne]

theorem omega_real :
    omegaAx.Real V D σ ζ ↔ (V 7 (σ 0) (σ 0) → Omega V (σ 0)) := by
  simp (disch := decide) only [omegaAx,tag,real_imp,Real,real_all,inductive_real,bel,
    Mem,Omega,update_self,update_of_ne]

theorem dom_real :
    oldAx.Real V D σ ζ ↔ (V 3 (σ 0) (σ 0) → (V 9 (σ 1) (σ 1) ↔ Mem V (σ 1) (σ 0))) := by
  rw [oldAx,real_imp,real_iffF]
  rfl

theorem height_real :
    heightAx.Real V D σ ζ ↔
      (V 5 (σ 0) (σ 0) → (Mem V (σ 1) (σ 0) ↔ V 9 (σ 1) (σ 1) ∧ Ord V (σ 1))) := by
  simp (disch := decide) only [heightAx,real_imp,real_iffF,Real,tag,ord_real,bel,Mem]

theorem num_real :
    numbers.Real V D σ ζ ↔
      (V 7 (σ 0) (σ 0) → (NatObj V (σ 1) ↔ Mem V (σ 1) (σ 0))) := by
  rw [numbers,real_imp,real_iffF]
  rfl

theorem shared_real : sameOmega.Real V D σ ζ ↔ (V 7 (σ 0) (σ 0) → V 9 (σ 0) (σ 0)) :=
  real_imp _ _

theorem head_real :
    headTrans.Real V D σ ζ ↔ (V 3 (σ 0) (σ 0) → Trans V (σ 0)) := by
  rw [headTrans,real_imp,trans_real 0 (by decide) (by decide)]
  rfl

/-- Ordinary set axioms with full separation. The schemes quantify over
pure membership matrices with arbitrary assignments of their parameters. -/
structure Model (V : ℕ → U → U → Prop) : Prop where
  ext : Valid V (fun _ => True) extensional
  empty : Valid V (fun _ => True) emptyAx
  pair : Valid V (fun _ => True) pairAx
  union : Valid V (fun _ => True) unionAx
  infinity : Valid V (fun _ => True) infinityAx
  regular : Valid V (fun _ => True) regAx
  separate : ∀ p : Formula, Matrix false p → ¬ p.free false 2 → ∀ σ ζ,
    ∃ y, ∀ x, Mem V x y ↔ Mem V x (σ 1) ∧
      p.Real V (fun _ => True) (update σ 0 x) ζ
  replace : ∀ p : Formula, Matrix false p → ¬ p.free false 3 → ¬ p.free false 4 → ∀ σ ζ,
    (∀ x, Mem V x (σ 2) → ∃ y, ∀ z,
      p.Real V (fun _ => True) (update (update σ 0 x) 1 z) ζ ↔ z = y) →
    ∃ a, ∀ z, Mem V z a ↔ ∃ x, Mem V x (σ 2) ∧
      p.Real V (fun _ => True) (update (update σ 0 x) 1 z) ζ

theorem model_iff :
    (∀ p, Head p → Valid V (fun _ => True) p) ↔ Model V := by
  constructor
  · intro h
    exact ⟨h _ (.basic .ext),h _ (.basic .empty),h _ (.basic .pair),h _ (.basic .union),
      h _ (.basic .infinity),h _ (.basic .reg),
      fun _ m a σ ζ => (real_select a).mp (h _ (.basic (.sep m a)) σ ζ (fun _ => trivial)),
      fun _ m a b σ ζ => (real_replace a b).mp (h _ (.replace m a b) σ ζ (fun _ => trivial))⟩
  · intro h p q
    cases q with
    | basic r =>
      cases r with
      | ext => exact h.ext
      | empty => exact h.empty
      | pair => exact h.pair
      | union => exact h.union
      | infinity => exact h.infinity
      | reg => exact h.regular
      | sep m a => exact fun σ ζ _ => (real_select a).mpr (h.separate _ m a σ ζ)
    | replace m a b => exact fun σ ζ _ => (real_replace a b).mpr (h.replace _ m a b σ ζ)

end Head


structure HeadData (V : ℕ → U → U → Prop) where
  base : ∀ p, Basic true p → Valid V (fun _ => True) p
  carrier : U
  height : U
  omega : U
  nameA : Head.Named V 3 carrier
  nameHeight : Head.Named V 5 height
  nameOmega : Head.Named V 7 omega
  old : ∀ x, V 9 x x ↔ Mem V x carrier
  trans : Head.Trans V carrier
  least : Head.Omega V omega
  numbers : ∀ x, NatObj V x ↔ Mem V x omega
  shared : V 9 omega omega
  ordinals : ∀ x, Mem V x height ↔ V 9 x x ∧ Head.Ord V x
  model : Head.Model (part V)

namespace HeadData

variable (h : HeadData V)
include h

theorem inhabited : Nonempty (Old V) := ⟨⟨h.omega,h.shared⟩⟩

theorem closed {x y : U} (a : V 9 x x) (m : Mem V y x) : V 9 y y :=
  (h.old y).mpr (h.trans _ ((h.old x).mp a) y m)

theorem num_old (x : Num V) : V 9 x.val x.val :=
  h.closed h.shared ((h.numbers _).mp x.property)

/-- The two natural-number domains agree literally on underlying objects. -/
def sameNumbers : Num (part V) ≃ Num V where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h.num_old x⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem height_ord : Head.Ord V h.height := by
  constructor
  · intro x hx y hy
    obtain ⟨a,p⟩ := (h.ordinals _).mp hx
    refine (h.ordinals y).mpr ⟨h.closed a hy,p.2 y hy,?_⟩
    exact fun z hz => p.2 z (p.1 y hy z hz)
  · exact fun x l => ((h.ordinals x).mp l).2.1

theorem trans_iff (x : Old V) : Head.Trans (part V) x ↔ Head.Trans V x.val := by
  constructor
  · intro p y l z m
    have a := h.closed x.property l
    exact p ⟨y,a⟩ l ⟨z,h.closed a m⟩ m
  · exact fun p y l z m => p y.val l z.val m

theorem height_iff (x : Old V) : Mem V x.val h.height ↔ Head.Ord (part V) x := by
  rw [h.ordinals,and_iff_right x.property]
  exact and_congr (h.trans_iff x).symm
    ⟨fun f y l => (h.trans_iff y).mpr (f _ l),
      fun f y l => (h.trans_iff ⟨y,h.closed x.property l⟩).mp (f _ l)⟩

theorem inside_head (a : Head p) : Valid V (fun _ => True) (inside p) :=
  (inside_iff a.first h.inhabited).mpr (Head.model_iff.mpr h.model _ a)

theorem boundary (p : Formula) (b : Boundary p) : Valid V (fun _ => True) p := by
  cases b with
  | basic m => exact h.base _ m
  | head a => exact h.inside_head a
  | A => exact fun _ _ _ => (Head.name_real _).mpr ⟨_,h.nameA⟩
  | a => exact fun _ _ _ => (Head.name_real _).mpr ⟨_,h.nameHeight⟩
  | omega => exact fun _ _ _ => (Head.name_real _).mpr ⟨_,h.nameOmega⟩
  | dom =>
    intro σ ζ _
    apply Head.dom_real.mpr
    intro a
    rw [(h.nameA _).mp a]
    exact h.old _
  | trans => exact fun _ _ _ => Head.head_real.mpr fun a => (h.nameA _).mp a ▸ h.trans
  | isOmega => exact fun _ _ _ => Head.omega_real.mpr fun a => (h.nameOmega _).mp a ▸ h.least
  | num =>
    intro σ ζ _
    apply Head.num_real.mpr
    intro a
    rw [(h.nameOmega _).mp a]
    exact h.numbers _
  | shared => exact fun _ _ _ => Head.shared_real.mpr fun a => (h.nameOmega _).mp a ▸ h.shared
  | height =>
    intro σ ζ _
    apply Head.height_real.mpr
    intro a
    rw [(h.nameHeight _).mp a]
    exact h.ordinals _

end HeadData

theorem boundary_iff [Nonempty U] :
    (∀ p, Boundary p → Valid V (fun _ => True) p) ↔ Nonempty (HeadData V) := by
  constructor
  · intro b
    have test {p : Formula} (bp : Boundary p) (x y : U) :
        p.Real V (fun _ => True) (update (fun _ => x) 1 y) (fun _ _ => False) :=
      b p bp _ _ (fun _ => trivial)
    have named (r : ℕ) (bp : Boundary (nameAx r)) : ∃ a, Head.Named V r a :=
      (Head.name_real r).mp (test bp (Classical.arbitrary U) (Classical.arbitrary U))
    obtain ⟨A,hA⟩ := named 3 .A
    obtain ⟨a,ha⟩ := named 5 .a
    obtain ⟨w,hw⟩ := named 7 .omega
    have A0 := (hA A).mpr rfl
    have a0 := (ha a).mpr rfl
    have w0 := (hw w).mpr rfl
    have old (x) : V 9 x x ↔ Mem V x A := by
      have q := Head.dom_real.mp (test .dom A x)
      simp only [update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q A0
    have tr : Head.Trans V A := by
      have q := Head.head_real.mp (test .trans A A)
      simp only [update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q A0
    have least : Head.Omega V w := by
      have q := Head.omega_real.mp (test .isOmega w w)
      simp only [update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q w0
    have num (x) : NatObj V x ↔ Mem V x w := by
      have q := Head.num_real.mp (test .num w x)
      simp only [update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q w0
    have shared : V 9 w w := by
      have q := Head.shared_real.mp (test .shared w w)
      simp only [update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q w0
    have height (x) : Mem V x a ↔ V 9 x x ∧ Head.Ord V x := by
      have q := Head.height_real.mp (test .height a x)
      simp only [update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at q
      exact q a0
    refine ⟨⟨fun _ h => b _ (.basic h),A,a,w,hA,ha,hw,old,tr,least,num,shared,height,
      Head.model_iff.mp ?_⟩⟩
    exact fun p hp => (inside_iff hp.first ⟨⟨w,shared⟩⟩).mp (b _ (.head hp))
  · rintro ⟨h⟩
    exact h.boundary


namespace HeadData
variable (h : HeadData V)
include h

/-- The named ω is also the least inductive set in the head. -/
theorem omega_head : Head.Omega (part V) ⟨h.omega,h.shared⟩ := by
  have transfer (x : Old V) : Head.Inductive (part V) x ↔ Head.Inductive V x.val := by
    constructor
    · rintro ⟨⟨u,m,empty⟩,step⟩
      refine ⟨⟨u.val,m,fun y l => empty ⟨y,h.closed u.property l⟩ l⟩,?_⟩
      intro v l
      have hv := h.closed x.property l
      obtain ⟨w,hw,p⟩ := step ⟨v,hv⟩ l
      refine ⟨w.val,hw,fun z => ?_⟩
      constructor
      · intro r
        rcases (p ⟨z,h.closed w.property r⟩).mp r with q|q
        · exact .inl q
        · exact .inr (congrArg Subtype.val q)
      · rintro (r|rfl)
        · exact (p ⟨z,h.closed hv r⟩).mpr (.inl r)
        · exact (p _).mpr (.inr rfl)
    · rintro ⟨⟨u,m,empty⟩,step⟩
      refine ⟨⟨⟨u,h.closed x.property m⟩,m,fun y => empty y.val⟩,?_⟩
      intro v l
      obtain ⟨w,hw,p⟩ := step v.val l
      exact ⟨⟨w,h.closed x.property hw⟩,hw,fun z =>
        (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩
  exact ⟨(transfer _).mpr h.least.1,
    fun a e x l => h.least.2 a.val ((transfer a).mp e) x.val l⟩

theorem hc_iff :
    Valid V (fun _ => True) (inside hcAx) ↔ Graph.HC (part V) := by
  rw [inside_iff hcAx_first h.inhabited]
  exact ⟨fun v => hcAx_real.mp (v (fun _ => ⟨h.omega,h.shared⟩) (fun _ _ => False)
    (fun _ => trivial)), fun e _ _ _ => hcAx_real.mpr e⟩

theorem choice_iff :
    Valid V (fun _ => True) (inside choiceAx) ↔ Graph.Choice (part V) := by
  rw [inside_iff choiceAx_first h.inhabited]
  exact ⟨fun v => choiceAx_real.mp (v (fun _ => ⟨h.omega,h.shared⟩) (fun _ _ => False)
    (fun _ => trivial)), fun e _ _ _ => choiceAx_real.mpr e⟩

theorem noEnum_iff :
    Valid V (fun _ => True) noEnumAx ↔ ¬∃ f, Graph.Surj V f h.omega h.height := by
  constructor
  · intro v
    exact (noEnumAx_real.mp (v (fun _ => h.omega) (fun _ _ => False) (fun _ => trivial)))
      _ ((h.nameOmega _).mpr rfl) _ ((h.nameHeight _).mpr rfl)
  · intro absent σ ζ _
    apply noEnumAx_real.mpr
    intro w hw a ha
    rw [(h.nameOmega _).mp hw,(h.nameHeight _).mp ha]
    exact absent

/-- Every nonempty head set has a graph on the very same named ω when
the HC axiom is included. This assertion stays inside the head. -/
theorem head_surj (hc : Valid V (fun _ => True) (inside hcAx))
    (x : Old V) (non : ∃ y, Mem (part V) y x) :
    ∃ f, Graph.Surj (part V) f ⟨h.omega,h.shared⟩ x :=
  (h.hc_iff.mp hc) _ ((h.nameOmega _).mpr rfl) _ non

end HeadData

#print axioms Head.model_iff
#print axioms HeadData.sameNumbers
#print axioms HeadData.height_iff
#print axioms HeadData.height_ord
#print axioms HeadData.omega_head
#print axioms HeadData.head_surj
#print axioms boundary_iff

end OmegaY.PTO.Gap.Thin
