import OneYTruth.BareGap.Histories
import OneYTruth.Gap.AuxTower

/-! Finite extension by classes whose membership can be read over the background. Ground objects keep precisely their old members. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}
def Normal (x : Tree (W)) :=
  C.Unary x.base ∧ x.kids.toFinset.toList = x.kids ∧
    (x.kids = [] → ¬∃ y, ∀ z, Mem P z y ↔ z ∈ x.base)

inductive OK : Tree (W) → Prop where
  | step (x : Tree (W)) : Normal (C:=C) x →
      (∀ y ∈ x.kids, OK y) → OK x

abbrev Extra (C : Coding H P) :=
  {x : Tree (W) // OK (C:=C) x}

theorem normal (x : Extra C) : Normal (C:=C) x.val := by
  cases x.property with | step _ p _ => exact p

theorem sub (x : Extra C) {y : Tree (W)} (e : y ∈ x.val.kids) : OK (C:=C) y := by
  cases x.property with | step _ _ d => exact d y e

abbrev Space (C : Coding H P) :=
  _root_.Sum W (Extra C)

def base : Space C → Set (W)
  | .inl u => {x | Mem P x u}
  | .inr t => t.val.base

def kids : Space C → Set (Extra C)
  | .inl _ => ∅
  | .inr t => {x | x.val ∈ t.val.kids}

def mem : Space C → Space C → Prop
  | .inl u,t => u ∈ base t
  | .inr x,t => x ∈ kids t

theorem finite (t : Space C) : (kids t).Finite := by
  cases t with
  | inl => exact Set.finite_empty
  | inr t =>
    exact (t.val.kids.finite_toSet).preimage Subtype.val_injective.injOn

theorem pure (t : Space C) (x : W) :
    mem t (.inl x) ↔ ∃ y, Mem P y x ∧ t = .inl y := by
  cases t <;> simp [mem,base,kids]

theorem ext (G : HeadData P) {x y : Space C} (e : ∀ z, mem z x ↔ mem z y) : x = y := by
  have impossible (x : W) (y : Extra C)
      (u : ∀ z, mem z (.inl x) ↔ mem z (.inr y)) : False := by
    refine (normal y).2.2 ?_ ⟨x,fun z => u (.inl z)⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z h
    exact (u (.inr ⟨z,sub y h⟩)).mpr h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg _ (Canonical.ext G x y fun z => e (.inl z))
    | inr y => exact (impossible _ _ e).elim
  | inr x =>
    cases y with
    | inl y => exact (impossible _ _ (fun z => (e z).symm)).elim
    | inr y =>
      have a : x.val.base = y.val.base := Set.ext fun z => e (.inl z)
      have b : x.val.kids.toFinset = y.val.kids.toFinset := by
        ext z
        rw [List.mem_toFinset,List.mem_toFinset]
        exact ⟨fun h => (e (.inr ⟨z,sub x h⟩)).mp h,fun h => (e (.inr ⟨z,sub y h⟩)).mpr h⟩
      have c := congrArg Finset.toList b
      rw [(normal x).2.1,(normal y).2.1] at c
      apply congrArg Sum.inr
      apply Subtype.ext
      have eta (t : Tree (W)) : Tree.node t.base t.kids = t := by cases t; rfl
      exact (eta _).symm.trans ((congrArg₂ Tree.node a c).trans (eta _))

theorem make {Q : Space C → Prop}
    (d : C.Unary (fun z => Q (.inl z)))
    (f : {z : Extra C | Q (.inr z)}.Finite) :
    ∃ y, ∀ z, mem z y ↔ Q z := by
  let p := {z : W | Q (.inl z)}
  let s := (f.toFinset.image Subtype.val)
  have e (x : Tree (W)) : x ∈ s.toList ↔ ∃ t : Extra C, Q (.inr t) ∧ t.val = x := by
    simp [s]
  by_cases a : s.toList = [] ∧ ∃ y, ∀ z, Mem P z y ↔ z ∈ p
  · obtain ⟨u,y,l⟩ := a
    refine ⟨.inl y,?_⟩
    rintro (z|z)
    · exact l z
    have n : ¬Q (.inr z) := fun h => List.not_mem_nil ((u ▸ (e _).mpr ⟨z,h,rfl⟩))
    exact iff_of_false id n
  let x := Tree.node p s.toList
  have ok : OK (C:=C) x := by
    refine .step _ ⟨d,?_,fun h t => a ⟨h,t⟩⟩ ?_
    · simp [x,Tree.kids]
    intro z k
    obtain ⟨t,_,rfl⟩ := (e z).mp k
    exact t.property
  refine ⟨.inr ⟨x,ok⟩,?_⟩
  rintro (z|z)
  · rfl
  refine (e z.val).trans ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨w,h,k⟩
  exact (show w = z from Subtype.ext k) ▸ h

theorem apply_unary {Q : W → Prop} (d : C.Unary Q) {Y : Type} {Δ : Set (Y → U)} {u : Y → W}
    (a : C.Computed Δ u) : Def V Δ (fun y => Q (u y)) := by
  have r := Coding.Computed.ex (C := C) (P := fun y z => u y = z ∧ Q z)
    (((a.fst _).eq (Coding.Computed.new C Δ)).and
      (d.comp (a := Prod.snd) (Term.snd _ _)))
  exact r.congr fun _ => by simp

theorem classObj {P : W → Prop} (d : C.Unary P) :
    ∃ y : Space C, ∀ z, mem z y ↔ ∃ w, P w ∧ z = .inl w := by
  apply make
  · refine Coding.Unary.old ?_
    intro X Γ f v
    exact (apply_unary (C:=C) (Q:=P) d v).congr fun _ => by simp
  simp


theorem members (x : Space C) : C.Unary (base x) := by
  cases x with
  | inl x =>
    refine Coding.Unary.old ?_
    intro X Γ f t
    exact t.mem (Coding.Computed.const C x)
  | inr x => exact (normal x).1

def Induct (C : Coding H P) :=
  ∀ {Q : W → Prop}, C.Unary Q → (∀ x, (∀ y, Mem P y x → Q y) → Q x) → ∀ x, Q x

theorem regular (h : Induct C) (x : Space C) (n : ∃ z, mem z x) :
    ∃ z, mem z x ∧ ∀ w, mem w z → ¬mem w x := by
  by_cases l : ∃ z, z ∈ base x
  · obtain ⟨z,m⟩ := l
    have d : C.Unary (fun z => z ∉ base x) := Def.neg (members x)
    by_contra p
    refine h (Q:=fun z => z ∉ base x) d ?_ z m
    intro y ih b
    apply p
    refine ⟨.inl y,b,?_⟩
    intro w t
    obtain ⟨u,k,rfl⟩ := (pure _ _).mp t
    exact ih _ k
  have ne : (kids x).Nonempty := by
    obtain ⟨y,a⟩ := n
    cases y with
    | inl z => exact (l ⟨_,a⟩).elim
    | inr y => exact ⟨y,a⟩
  obtain ⟨y,b,a⟩ := Set.Finite.exists_minimalFor (fun z : Extra C => sizeOf z.val) (kids x) (finite x) ne
  refine ⟨.inr y,b,?_⟩
  rintro (z|z) m t
  · exact l ⟨_,t⟩
  have k : sizeOf z.val < sizeOf y.val := Aux.Tower.Tree.smaller m
  exact k.not_ge (a t k.le)

#print axioms regular
#print axioms classObj
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
