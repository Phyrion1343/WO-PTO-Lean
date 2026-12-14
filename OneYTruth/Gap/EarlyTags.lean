import OneYTruth.Gap.EarlyCut

/-!
# The old universe and its height in the name model

The terminal cut of the first block represents the entire old carrier.
Its ordinal trace is obtained by a single standard formula. Assigning
tags to these two sets and to the shared omega leaves the membership
relation and all pure comprehension tests unchanged.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

def Coding.retag {W : Type} {A B : ℕ → W → W → Prop} (c : Coding H A)
    (h : Mem A = Mem B) : Coding H B where
  read := c.read
  full := c.full
  eq := c.eq
  mem := by rw [← h]; exact c.mem

namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

def tag (S : Names.System (Index H k) (Symbol H k)) (a b w : S.Obj) :
    ℕ → S.Obj → S.Obj → Prop
  | 0 => S.mem
  | 1 => fun x _ => S.mem x w
  | 3 => fun x _ => x = a
  | 5 => fun x _ => x = b
  | 7 => fun x _ => x = w
  | 9 => fun x _ => S.mem x a
  | _ => fun _ _ => False

include T in
theorem boundary (D : Diagram S P) :
    ∃ a b, (∀ z, S.mem z a ↔ ∃ x, view vl S x = z) ∧
      (∀ z, S.mem z b ↔ S.mem z a ∧ Head.Ord P z) := by
  let i := blockEnd H k
  have ne : (S.level i).Nonempty := ⟨_,T.contains vl (NatPlus.wObj H)⟩
  obtain ⟨j,l⟩ := D.next i
  obtain ⟨a,_,s⟩ := Presented.make D l ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,_,r⟩ := D.define l (Thin.Index.Pure.ordinal_matrix 0) (fun _ => ⟨x,hx⟩)
  have eq (z) : S.mem z a ↔ ∃ x, view vl S x = z := by
    rw [← D.member,s,T.cut_level vl]
  have full (y : S.level i) :
      NotationAt.holds S i (update (fun _ => ⟨x,hx⟩) 0 y) (Thin.Index.ordinal 0) ↔
        Head.Ord P y.val := by
    rw [NotationAt.holds,Thin.Index.ordinal_real,update_self]
    have trans (u : S.level i) :
        Head.Trans (signed S i) u ↔ Head.Trans P u.val := by
      unfold Head.Trans
      rw [D.member]
      exact ⟨fun t z m v n => t ⟨_,S.transitive m u.property⟩ m ⟨_,S.transitive n
        (S.transitive m u.property)⟩ n,fun t z m v n => t _ m _ n⟩
    refine and_congr (trans _) ?_
    constructor
    · intro p z m
      rw [D.member] at m
      exact (trans ⟨_,S.transitive m y.property⟩).mp (p _ m)
    intro p z m
    apply (trans z).mpr
    apply p
    rw [D.member]
    exact m
  refine ⟨a,b,eq,fun y => ?_⟩
  rw [r,show S.mem y a ↔ y ∈ S.level i from by rw [← D.member,s]]
  exact ⟨fun ⟨z,h,u⟩ => h ▸ And.intro z.property ((full z).mp u),
    fun ⟨v,t⟩ => ⟨⟨y,v⟩,rfl,(full _).mpr t⟩⟩

include T in
theorem lift_copy (d : EarlyRead S C) (m : Mem P = S.mem)
    (marked : ∀ z, P 9 z z ↔ ∃ x, view vl S x = z) :
    ∃ e : Old V ≃ Old P, (∀ x, (e x).val = view vl S x) ∧
      (∀ x y, Mem (part V) x y ↔ Mem (part P) (e x) (e y)) ∧
      (∀ {X : Type} {Γ : Set (X → U)} (a : X → Old V),
        Term Γ (fun x => (a x).val) → C.Computed Γ (fun x => (e (a x)).val)) := by
  let u : Old V → Old P := fun x => ⟨view vl S x,(marked _).mpr ⟨x,rfl⟩⟩
  have bij : Bijective u := by
    refine ⟨fun x y e => T.injective vl (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨x,e⟩ := (marked _).mp y.property
    exact ⟨x,Subtype.ext e⟩
  refine ⟨Equiv.ofBijective u bij,fun _ => rfl,?_,fun x t => read vl d x t⟩
  intro x y
  change _ ↔ Mem P (view vl S x) (view vl S y)
  rw [m]
  exact T.mem vl _ _

include T in
theorem new_model (d : EarlyRead S C) (m : Mem P = S.mem) (s : S.Minima)
    (late : LateDef S) :
    ∃ (P' : ℕ → S.Obj → S.Obj → Prop) (e : Mem P = Mem P') (M : Model H k S P')
      (D : Copy (C.retag e) M.head), ∀ x, (D.e x).val = view vl S x := by
  obtain ⟨a,b,old,ord⟩ := T.boundary vl (T.diagram vl s late m)
  let w := view vl S (NatPlus.wObj H)
  let Q := tag S a b w
  have same : Mem Q = S.mem := rfl
  have e : Mem P = Mem Q := m
  have marked : ∀ z, Q 9 z z ↔ ∃ x, view vl S x = z := old
  obtain ⟨u,t,mem,read⟩ := T.lift_copy vl (C:=C.retag e) d same marked
  let D := T.diagram vl s late same
  have ind : Head.Omega Q w := T.least_omega vl (C:=C.retag e) d same
  have inf : Valid Q (fun _ => True) infinityAx := fun _ _ _ =>
    ⟨w,(Head.inductive_real 0 (by decide) (by decide)).mpr (by rw [update_self]; exact ind.1)⟩
  have tr : Head.Trans Q a := by
    intro x l y r
    obtain ⟨z,rfl⟩ := (old _).mp l
    exact (old _).mpr (T.early_down vl r)
  have h : ∀ z, Mem Q z b ↔ Q 9 z z ∧ Head.Ord Q z := by
    intro z
    unfold Head.Ord Head.Trans
    rw [← e]
    exact (congrFun (congrFun m z) b).to_iff.trans (ord z)
  let G : HeadData Q := {
    base := fun _ p => D.outer_axioms inf p
    carrier := a, height := b, omega := w
    nameA := fun _ => Iff.rfl
    nameHeight := fun _ => Iff.rfl
    nameOmega := fun _ => Iff.rfl
    old := fun _ => Iff.rfl
    trans := tr
    least := ind
    numbers := fun _ => Iff.rfl
    shared := (old _).mpr ⟨_,rfl⟩
    ordinals := h
    model := iso_head u mem H.model }
  have seed : ∃ x, S.stage x = beginIndex H k := by
    rw [T.stage]
    exact ⟨(beginIndex H k,NatPlus.wObj H),rfl⟩
  exact ⟨Q,e,⟨D,G,seed⟩,⟨u,mem,read⟩,t⟩

#print axioms new_model
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
