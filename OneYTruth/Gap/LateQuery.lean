import OneYTruth.Gap.LateDefine
import OneYTruth.Gap.EarlyPresent

/-! All level-membership queries and both minima of the quotient
follow from reading the names. In the element search we minimize over
every representative of every member, including older duplicates. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open OneY.PairPTO.ACA.Second Reduct Formula Function NameCode
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)} {i j : Index H k}
    {n m : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {φ : Formula}
    {σ : ℕ → S.level i} {τ : ℕ → Num V}
open BoundedDef HullTriangle
variable {X : Type} {Γ : Set (X → U)}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}

namespace NameRead
variable (d : NameRead S C)

include d in
theorem early : EarlyRead S C := by
  intro X Γ i x l r
  apply d (fun z => (baseDigit H k (i z),x z)) _ r
  refine ⟨Term.const _,?_⟩
  intro j
  by_cases h : j = Fin.last k
  · simp only [baseDigit,setLast,ofLex_toLex,if_pos h]; exact l
  simp only [baseDigit,setLast,ofLex_toLex,if_neg h]
  exact Term.const _

include d in
theorem query (stage : S.stage = Prod.fst) : Model.Query S C := by
  intro X Γ i l
  let a := fun x : Old V => x.val
  have b : Input H (up Γ a) (fun z => i z.1) :=
    ⟨l.first.fst _,fun j => (l.rest j).fst _⟩
  have defn : Def V (up Γ a) (fun z => ∃ j, j < i z.1 ∧
      ∃ y, S.name (j,y) = C.read z.2) := by
    apply some_index
    intro Y Δ π m j t
    refine (lt_ambient t (b.comp π m)).and ?_
    apply exOld H
    intro Z Θ ρ n y e
    have f := t.comp ρ (fun _ h => n.term (.inl h))
    exact (d (fun z => (j (ρ z),y z)) f e).eq
      (((Coding.Computed.new C Γ).comp _ m).comp ρ (fun _ h => n.term (.inl h)))
  refine defn.congr fun z => ?_
  constructor
  · rintro ⟨j,h,x,e⟩
    exact ⟨(j,x),by rw [stage]; exact h,e⟩
  rintro ⟨⟨j,x⟩,h,e⟩
  rw [stage] at h
  exact ⟨j,h,x,e⟩

include d in
theorem least (stage : S.stage = Prod.fst) {Q : S.Obj → Prop}
    (good : ∀ {Y : Type} {Δ : Set (Y → U)} {u : Y → S.Obj},
      C.Computed Δ u → Def V Δ (fun y => Q (u y)))
    (x : Symbol H k) (h : Q (S.name x)) :
    ∃ y, Q (S.name y) ∧ S.stage y ≤ S.stage x ∧
      ∀ z, S.stage z < S.stage y → ¬Q (S.name z) := by
  have b : Readable H k (fun i => ∃ a, Q (S.name (i,a))) := by
    intro X Γ i r t
    have l : Input H Γ i := ⟨r,t⟩
    refine exOld H ?_
    intro Y Δ π m a e
    exact good (d (fun y => (i (π y),a y)) (l.comp π (fun _ h => m.term (.inl h))) e)
  obtain ⟨j,⟨a,p⟩,u⟩ := least_address (P := fun i => ∃ a, Q (S.name (i,a))) b ⟨x.1,x.2,h⟩
  rw [stage]
  exact ⟨(j,a),p,le_of_not_gt fun t => u _ t ⟨x.2,h⟩,
    fun z l r => u _ l ⟨z.2,r⟩⟩

include d in
theorem minima (stage : S.stage = Prod.fst) (mem : Mem P = S.mem) : S.Minima := by
  constructor
  · intro x
    obtain ⟨y,e,l,n⟩ := d.least stage (Q := fun z => z = S.name x)
      (fun {_ _ _} t => t.eq (Coding.Computed.const C _)) x rfl
    exact ⟨_,(S.eq_name _ _).mp e,l,fun z h b => n z h ((S.eq_name _ _).mpr b)⟩
  rintro x ⟨u,h⟩
  have v : Mem P (S.name u) (S.name x) := by
    rw [mem]; exact S.child_member h
  obtain ⟨y,p,l,b⟩ := d.least stage (Q := fun z => Mem P z (S.name x))
    (fun {_ _ _} t => t.mem (Coding.Computed.const C _)) u v
  rw [mem] at p b
  exact ⟨y,l.trans_lt (S.old h),p,b⟩

#print axioms early
#print axioms query
#print axioms minima
end NameRead
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
