import OneYTruth.Gap.EarlyCopy
import OneYTruth.Gap.EarlyParams

/-! At an old stage all fixed finite formulas are realized in its
immediate successor. This is the old-address part of Diagram.define. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

open Parse
namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

abbrev Dom (i : O H) := Inside V (Early H vl i).val

def item (i : O H) (x : Dom vl i) : Old V :=
  ⟨x.val,H.closed (Early H vl i).property x.property⟩

include T in
theorem slots (i : O H) :
    ∃ e : Dom vl i ≃ S.level (baseDigit H k i), ∀ x, (e x).val = view vl S (item vl i x) := by
  let u : Dom vl i → S.level (baseDigit H k i) := fun x =>
    ⟨view vl S (item vl i x),(T.level vl _ _).mpr ⟨item vl i x,x.property,rfl⟩⟩
  have b : Bijective u := by
    refine ⟨fun x y e => Subtype.ext (congrArg (fun x : Old V => x.val)
      (T.injective vl (congrArg Subtype.val e))),?_⟩
    intro y
    obtain ⟨x,m,p⟩ := (T.level vl _ _).mp y.property
    exact ⟨⟨x.val,m⟩,Subtype.ext p⟩
  exact ⟨Equiv.ofBijective u b,fun _ => rfl⟩

include T vl in
theorem define {i : O H} {j : Index H k} (l : baseDigit H k i < j)
    {p : Formula} (m : Matrix false p) (σ : ℕ → S.level (baseDigit H k i)) :
    ∃ y ∈ S.level j, ∀ x, S.mem x y ↔
      ∃ z : S.level (baseDigit H k i), z.val = x ∧
        NotationAt.holds S (baseDigit H k i) (update σ 0 z) p := by
  obtain ⟨e,s⟩ := T.slots vl i
  have mem (x y : Dom vl i) :
      Mem (inner V (Early H vl i).val) x y ↔
        Mem (signed S (baseDigit H k i)) (e x) (e y) := by
    change _ ↔ S.mem (e x).val (e y).val
    rw [s,s]
    exact T.mem vl (item vl i x) (item vl i y)
  have read (x : Dom vl i) : EdgeCode.Sat (inner V (Early H vl i).val) p
      (update (e.symm ∘ σ) 0 x) ↔
      NotationAt.holds S (baseDigit H k i) (update σ 0 (e x)) p := by
    rw [equivalent m e mem]
    rw [comp_update,← comp_assoc,e.self_comp_symm,id_comp]
    rfl
  obtain ⟨d,t,r,f⟩ := early_defines H vl i
  let B := HullCatalog.window H
  have q := (B.row_absolute H _ _ _).mp r
  have h := (B.def_absolute H _ _ _ _).mp f
  obtain ⟨g,w,o⟩ := Truth.many_param H q h m (e.symm ∘ σ)
  obtain ⟨a,rfl⟩ := B.down _ _ w
  have v := (earlyOut_eq H vl i a).mpr ((B.mem _ _).mpr w)
  have b : view vl S a ∈ S.level j := by
    refine ⟨(baseDigit H k i,a),?_,?_⟩
    · rw [T.stage]; exact l
    rw [T.rename_view vl,v]
  refine ⟨_,b,fun x => ?_⟩
  rw [T.members vl]
  constructor
  · rintro ⟨y,n,rfl⟩
    obtain ⟨z,u,hit⟩ := (o y.val).mp n
    exact ⟨e z,(s z).trans (congrArg _ (Subtype.ext u)),(read z).mp hit⟩
  rintro ⟨z,rfl,hit⟩
  obtain ⟨u,rfl⟩ := e.surjective z
  exact ⟨item vl i u,(o _).mpr ⟨u,rfl,(read u).mpr hit⟩,(s u).symm⟩

#print axioms define
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
