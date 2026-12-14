import OneYTruth.Gap.EarlyRead
import OneYTruth.Gap.NameCopy

/-!
# Comparison restricted to old addresses

A mismatch in either direction would have a least left address. All
pairs of children of the corresponding names already agree, regardless
of the right address. Thus even an externally ill-founded comparison
table identifies exactly the old names with equal values.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

structure EarlyTable (H : HeadData V) (k : ℕ) (S : Names.System (Index H k) (Symbol H k)) : Prop where
  stage : S.stage = Prod.fst
  child : ∀ i x t, S.child t (baseDigit H k i,x) ↔
    ∃ j, j < i ∧ t.1 = baseDigit H k j ∧ Mem (part V) (EarlyOut H j t.2) (EarlyOut H i x)
  eq : ∀ {X : Type} {Γ : Set (X → U)} (i j : X → O H) (x y : X → Old V),
    Term Γ (fun z => mark (i z)) → Term Γ (fun z => mark (j z)) →
    Term Γ (fun z => (x z).val) → Term Γ (fun z => (y z).val) →
    Def V Γ (fun z => S.name (baseDigit H k (i z),x z) = S.name (baseDigit H k (j z),y z))

def EarlyRead (S : Names.System (Index H k) (Symbol H k)) {P : ℕ → S.Obj → S.Obj → Prop}
    (C : Coding H P) : Prop :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → O H) (x : X → Old V),
    Term Γ (fun z => mark (i z)) → Term Γ (fun z => (x z).val) →
    C.Computed Γ (fun z => S.name (baseDigit H k (i z),x z))

theorem EarlyRead.eq (d : EarlyRead S C) (i j : X → O H) (x y : X → Old V)
    (l : Term Γ (fun z => mark (i z))) (r : Term Γ (fun z => mark (j z)))
    (a : Term Γ (fun z => (x z).val)) (b : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => S.name (baseDigit H k (i z),x z) = S.name (baseDigit H k (j z),y z)) :=
  (d _ _ l a).eq (d _ _ r b)

namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

def Agree (S : Names.System (Index H k) (Symbol H k)) (i : O H) :=
  ∀ j x y, S.name (baseDigit H k i,x) = S.name (baseDigit H k j,y) ↔
    EarlyOut H i x = EarlyOut H j y

theorem out_eq_def (i j : X → O H) (x y : X → Old V)
    (l : Term Γ (fun z => mark (i z))) (r : Term Γ (fun z => mark (j z)))
    (a : Term Γ (fun z => (x z).val)) (b : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => EarlyOut H (i z) (x z) = EarlyOut H (j z) (y z)) := by
  have p : Def V Γ (fun z =>
      ∃ w, EarlyOut H (i z) (x z) = w ∧ EarlyOut H (j z) (y z) = w) := by
    refine exOld H ?_
    intro Y Δ π m w s
    exact (earlyOut_def H (i:=i ∘ π) (m.term l) (m.term a) s).and
      (earlyOut_def H (i:=j ∘ π) (m.term r) (m.term b) s)
  exact p.congr fun _ => by simp; exact eq_comm

include T in
theorem agree_def : Def V {mark} (Agree S) := by
  have l : Term {mark} (mark (H := H)) := .inl rfl
  refine allOrd ?_
  intro Y Δ π m j w
  refine allOld H ?_
  intro Z Θ ρ n x b
  refine allOld H ?_
  intro W Λ τ r y a
  let v := n.trans r
  let t := m.trans v
  exact (T.eq (π ∘ ρ ∘ τ) (j ∘ ρ ∘ τ) (x ∘ τ) y (t.term l) (v.term w) (r.term b) a).iff
    (out_eq_def _ _ _ _ (t.term l) (v.term w) (r.term b) a)

include T vl in
theorem child_at (i : O H) (x y : Old V) (m : Mem (part V) y (EarlyOut H i x)) :
    S.child (baseDigit H k (earlyBirth H vl y),y) (baseDigit H k i,x) := by
  refine (T.child _ _ _).mpr ⟨_,earlyOut_child H vl m,rfl,?_⟩
  change Mem (part V) (EarlyOut H (earlyBirth H vl y) y) _
  rwa [earlyOut_at]

include T vl in
theorem agree (i : O H) : Agree S i := by
  by_contra fail
  obtain ⟨i,no,min⟩ := least_ord T.agree_def.neg ⟨i,fail⟩
  have prev (j) (l : j < i) : Agree S j := not_not.mp (min _ l)
  apply no
  intro j x y
  constructor
  · intro e
    obtain ⟨p,q⟩ := (S.compare _ _).mp ((S.eq_name _ _).mp e)
    apply Image.ext H.model
    intro u
    constructor
    · intro m
      obtain ⟨⟨v,z⟩,c,h⟩ := p _ (T.child_at vl _ _ _ m)
      obtain ⟨b,_,rfl,n⟩ := (T.child _ _ _).mp c
      have g := (prev _ (earlyOut_child H vl m) b u z).mp ((S.eq_name _ _).mpr h)
      rw [earlyOut_at] at g
      exact g.symm ▸ n
    intro m
    obtain ⟨⟨v,z⟩,c,h⟩ := q _ (T.child_at vl _ _ _ m)
    obtain ⟨b,l,rfl,n⟩ := (T.child _ _ _).mp c
    have g := (prev b l _ z u).mp ((S.eq_name _ _).mpr h)
    rw [earlyOut_at] at g
    exact g ▸ n
  intro e
  apply (S.eq_name _ _).mpr
  apply (S.compare _ _).mpr
  constructor
  · rintro ⟨v,z⟩ c
    obtain ⟨b,l,rfl,n⟩ := (T.child _ _ _).mp c
    have m : Mem (part V) (EarlyOut H b z) (EarlyOut H j y) := e ▸ n
    refine ⟨_,T.child_at vl _ _ _ m,(S.eq_name _ _).mp ((prev b l _ _ _).mpr ?_)⟩
    exact (earlyOut_at _ _ _).symm
  rintro ⟨v,z⟩ c
  obtain ⟨b,_,rfl,n⟩ := (T.child _ _ _).mp c
  have m : Mem (part V) (EarlyOut H b z) (EarlyOut H i x) := e.symm ▸ n
  refine ⟨_,T.child_at vl _ _ _ m,(S.eq_name _ _).mp
    ((prev _ (earlyOut_child H vl m) _ _ _).mpr ?_)⟩
  exact earlyOut_at _ _ _

#print axioms agree
noncomputable def view (S : Names.System (Index H k) (Symbol H k)) (x : Old V) :=
  S.name (baseDigit H k (earlyBirth H vl x),x)

include T in
theorem rename_view (i : O H) (x : Old V) :
    S.name (baseDigit H k i,x) = view vl S (EarlyOut H i x) :=
  (T.agree vl i _ _ _).mpr (earlyOut_at H vl _).symm

include T in
theorem injective : Injective (view vl S) := by
  intro x y e
  have p := (T.agree vl _ _ x y).mp e
  rwa [earlyOut_at,earlyOut_at] at p

include T in
theorem members (z : S.Obj) (x : Old V) :
    S.mem z (view vl S x) ↔ ∃ y, Mem (part V) y x ∧ view vl S y = z := by
  rw [view,S.mem_iff]
  constructor
  · rintro ⟨⟨_,a⟩,h,rfl⟩
    obtain ⟨j,_,rfl,m⟩ := (T.child _ _ _).mp h
    rw [earlyOut_at] at m
    exact ⟨_,m,(T.rename_view vl _ _).symm⟩
  rintro ⟨y,m,rfl⟩
  exact ⟨_,T.child_at vl _ _ y (by rwa [earlyOut_at]),rfl⟩

include T in
theorem mem (x y : Old V) : Mem (part V) x y ↔ S.mem (view vl S x) (view vl S y) := by
  rw [T.members vl]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨_,m,e⟩ => T.injective vl e ▸ m⟩

include T in
theorem level (i : O H) (z : S.Obj) :
    z ∈ S.level (baseDigit H k i) ↔
      ∃ x, Mem (part V) x (Early H vl i) ∧ view vl S x = z := by
  constructor
  · rintro ⟨⟨t,a⟩,l,rfl⟩
    rw [T.stage] at l
    obtain ⟨j,u,rfl⟩ := base_below H (j:=t) l
    exact ⟨_,early_nest H vl (next_le H u) (earlyOut_mem H vl j a),(T.rename_view vl _ _).symm⟩
  rintro ⟨x,m,rfl⟩
  refine ⟨_,?_,rfl⟩
  rw [T.stage]
  exact base_lt H k ((early_iff H vl x i).mp m)

include T in
theorem union (z : S.Obj) :
    (∃ i, z ∈ S.level (baseDigit H k i)) ↔ ∃ x, view vl S x = z := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,_,e⟩ := (T.level vl _ _).mp h
    exact ⟨x,e⟩
  rintro ⟨x,rfl⟩
  obtain ⟨i,m⟩ := early_cover H vl x
  exact ⟨i,(T.level vl _ _).mpr ⟨x,m,rfl⟩⟩

#print axioms union
#print axioms mem
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
