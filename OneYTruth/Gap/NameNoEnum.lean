import OneYTruth.Gap.NamePacket

/-!
# Pulling an alleged enumeration back to the source

All pairs needed in the pullback are old objects of the source,
including pairs with arbitrarily large ordinal second coordinates.
Only bounded separation in the source is required to form the graph.
For extra values outside the embedded copy use the least ordinal.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {C : Coding H T}
  {a : W}

def DefGraph (H : HeadData V) (R : Num V → O H → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → Num V) (u : X → O H),
    Term Γ (fun x => (i x).val) → Term Γ (fun x => digit H (u x)) →
      Def V Γ (fun x => R (i x) (u x))

theorem DefGraph.surj {R : Num V → O H → Prop} (d : DefGraph H R)
    (full : ∀ i, ∃! x, R i x) (onto : ∀ x, ∃ i, R i x) :
    ∃ g, Graph.Surj V g H.omega H.height := by
  let Y := Old V
  let n := fun i : Num V => i.val
  let v := fun y : Y => y.val
  let cls (z : Y) := ∃ i u, R i u ∧ Graph.Pair V z.val i.val (digit H u)
  have defn : Def V {v} cls := by
    let j := (Term.snd {v} n).fst (digit H)
    let u := Term.snd (up {v} n) (digit H)
    let z := ((show Term {v} v from .inl rfl).fst n).fst (digit H)
    exact (((d (fun x => x.1.2) Prod.snd j u).and (PacketTower.pair z j u)).ex
      (digit_bound H)).ex (BoundedDef.numbers H)
  obtain ⟨g,m,t⟩ := defn.separate H H.carrier (fun x => (H.old _).mp x.property)
  have clean : Graph.Clean V g H.omega := by
    intro z h
    obtain ⟨i,u,_,p⟩ := (t ⟨z,(H.old _).mpr (m _ h)⟩).mp h
    exact ⟨_,_,(H.numbers _).mp i.property,p⟩
  have read (i : Num V) (z : U) :
      Graph.Entry V g i.val z ↔ ∃ u, R i u ∧ digit H u = z := by
    constructor
    · rintro ⟨p,b,e⟩
      obtain ⟨j,u,q,f⟩ := (t ⟨p,(H.old _).mpr (m _ b)⟩).mp b
      obtain rfl := Subtype.ext (e.injective f).1
      exact ⟨u,q,(f.injective e).2⟩
    rintro ⟨u,h,rfl⟩
    obtain ⟨z,l⟩ := Image.pair H.model (OldInduction.old H i) (obj H u)
    have r := (Image.pair_part H _ _ _).mp l
    exact ⟨z.val,(t z).mpr ⟨i,u,h,r⟩,r⟩
  have domain : Graph.OnDomain V g H.omega := by
    refine ⟨clean,?_⟩
    intro z h
    obtain ⟨i,rfl⟩ := (BoundedDef.numbers H _).mp h
    obtain ⟨u,p,k⟩ := full i
    refine ⟨_,(read _ _).mpr ⟨u,p,rfl⟩,?_⟩
    intro y l
    obtain ⟨w,f,rfl⟩ := (read _ _).mp l
    exact congrArg _ (k _ f)
  refine ⟨g,domain,?_⟩
  intro y
  rw [digit_bound H]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨i,h⟩ := onto u
    exact ⟨_,(read _ _).mpr ⟨_,h,rfl⟩⟩
  rintro ⟨i,e⟩
  obtain ⟨j,rfl⟩ := (BoundedDef.numbers H _).mp (domain.domain e)
  obtain ⟨u,_,t⟩ := (read _ _).mp e
  exact ⟨u,t⟩

theorem Digits.pull (D : Digits C a) (G : HeadData T)
    (e : Num V → Num T) (surj : Function.Surjective e)
    (eq : ∀ {X : Type} {Γ : Set (X → U)} (i : X → Num V),
      Term Γ (fun x => (i x).val) → C.Computed Γ (fun x => (e (i x)).val))
    {g : W} (t : Graph.Surj T g G.omega a) :
    ∃ f, Graph.Surj V f H.omega H.height := by
  let E := fun i u => Graph.Entry T g (e i).val (D.val u)
  let R := fun i u => E i u ∨ u = zero H ∧ ¬∃ v, E i v
  have rel : DefGraph H E := fun i u p l =>
    (Coding.Computed.const C g).entry (eq i p) (D.query u l)
  have d : DefGraph H R := by
    intro X Γ i u p l
    have b : Def V Γ (fun x => u x = zero H) :=
      (Def.eq l (Term.const (digit H (zero H)))).congr fun _ =>
        ⟨fun h => obj_inj H (Subtype.ext h),fun h => congrArg _ h⟩
    exact (rel i u p l).or (b.and
      ((rel (fun z => i z.1) Prod.snd (p.fst _) (Term.snd _ _)).ex (digit_bound H)).neg)
  apply d.surj
  · intro i
    by_cases h : ∃ u, E i u
    · obtain ⟨u,s⟩ := h
      refine ⟨u,.inl s,?_⟩
      rintro v (l|⟨_,q⟩)
      · have y := t.1.single l s
        apply le_antisymm
        · exact le_of_not_gt fun m => Canonical.irreflexive G _ (y ▸ D.lt m)
        exact le_of_not_gt fun m => Canonical.irreflexive G _ (y ▸ D.lt m)
      exact (q ⟨_,s⟩).elim
    exact ⟨_,.inr ⟨rfl,h⟩,fun _ r => (r.resolve_left fun p => h ⟨_,p⟩).1⟩
  intro x
  obtain ⟨i,r⟩ := (t.2 _).mp (D.inside x)
  obtain ⟨n,rfl⟩ := (BoundedDef.numbers G _).mp (t.1.domain r)
  obtain ⟨j,rfl⟩ := surj n
  exact ⟨j,.inl r⟩

attribute [local instance] indexOrder
variable {Y F J N : Type} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
namespace Model
variable (M : Model H k S P)

theorem nat_onto : Function.Surjective M.nat := by
  intro n
  have h := (M.head.numbers _).mp n.property
  rw [← M.omega,M.below] at h
  obtain ⟨j,m,t⟩ := h
  obtain ⟨i,rfl⟩ := (low_iff H _).mp m
  exact ⟨i,Subtype.ext t⟩

theorem noEnum (q : Query S C) (D : Digits C M.head.height)
    (no : ¬∃ f, Graph.Surj V f H.omega H.height) :
    ¬∃ f, Graph.Surj P f M.head.omega M.head.height := by
  rintro ⟨g,r⟩
  exact no (D.pull M.head M.nat M.nat_onto (fun _ t => M.nat_query q t) r)

#print axioms noEnum
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
