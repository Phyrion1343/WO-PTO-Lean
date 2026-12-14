import OneYTruth.Gap.EarlyTable

/-! Identification of the old set universe of the quotient. No
well-foundedness argument or choice of representatives in the head
is required. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open HullTriangle
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {S : Names.System (Index H k) (Symbol H k)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

namespace EarlyTable
variable (T : EarlyTable H k S) (vl : Constructible Truth.checks (part V))

theorem read (d : EarlyRead S C) (x : X → Old V) (t : Term Γ (fun z => (x z).val)) :
    C.Computed Γ (fun z => view vl S (x z)) := by
  have g : Def V (up Γ (fun a : Old V => a.val)) (fun z =>
      ∃ i, earlyBirth H vl (x z.1) = i ∧ S.name (baseDigit H k i,x z.1) = C.read z.2) := by
    refine exOrd ?_
    intro Y Δ π m i e
    have l := m.term (t.fst (fun a : Old V => a.val))
    exact (earlyBirth_def H vl (x := fun z => x (π z).1) l e).and
      ((d i (fun z => x (π z).1) e l).eq
        (Coding.Computed.raw C (a := fun z => (π z).2) (m.term (Term.snd _ _))))
  exact g.congr fun _ => by simp [view]

include T vl in
theorem copy (G : HeadData P) (d : EarlyRead S C) (m : Mem P = S.mem)
    (marked : ∀ z, P 9 z z ↔ ∃ i, z ∈ S.level (baseDigit H k i)) :
    Nonempty (Copy C G) := by
  let u : Old V → Old P := fun x =>
    ⟨view vl S x,(marked _).mpr ((T.union vl _).mpr ⟨x,rfl⟩)⟩
  have bij : Bijective u := by
    refine ⟨fun x y e => T.injective vl (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨x,e⟩ := (T.union vl _).mp ((marked _).mp y.property)
    exact ⟨x,Subtype.ext e⟩
  refine ⟨Equiv.ofBijective u bij,?_,fun x t => read vl d x t⟩
  intro x y
  change _ ↔ Mem P (view vl S x) (view vl S y)
  rw [m]
  exact T.mem vl _ _

#print axioms copy
end EarlyTable
end OmegaY.PTO.Gap.Thin.HeadClock
