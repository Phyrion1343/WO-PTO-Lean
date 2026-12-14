import OneYTruth.Gap.NameRelation

/-!
# A sum certificate from the isomorphism of its final interval

The initial segment uses the identity, the final interval uses the
given map. Both parts are combined in a single bounded relation.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

open PacketTower
variable {R : U → U → Prop}

structure Stretch (V : ℕ → U → U → Prop) (a b c : U) (R : U → U → Prop) : Prop where
  small : Small₂ V R
  clean : ∀ j r, R j r → Mem V j b ∧ Mem V r c ∧ PacketTower.Below V a r
  total : ∀ j, Mem V j b → ∃ r, R j r
  cover : ∀ r, Mem V r c → ¬Mem V r a → ∃ j, R j r
  cmp : ∀ j r, R j r → ∀ u s, R u s → (r = s ↔ j = u) ∧ (Mem V r s ↔ Mem V j u)

theorem Stretch.operation (D : Stretch V a b c R) (H : HeadData V)
    (m : Mem V a c) (o : Head.Ord V c) :
    ∃ S, Operation V false a b c S := by
  obtain ⟨z,_,l⟩ := PacketTower.zero H
  obtain ⟨w,h⟩ := PacketTower.one H
  have lt := zero_in_one H l h
  have ne : z ≠ w := fun t => Canonical.irreflexive H _ (t ▸ lt)
  let S := fun i j r => (i = z ∧ Mem V j a ∧ j = r) ∨ (i = w ∧ R j r)
  refine ⟨S,?_,?_,?_,?_,?_⟩
  · exact fun p q u => ((Def.eq p (.const z)).and
      ((Def.mem q (.const a)).and (Def.eq q u))).or ((Def.eq p (.const w)).and (D.small q u))
  · rintro i j r (⟨rfl,p,rfl⟩|⟨rfl,p⟩)
    · exact ⟨.inl ⟨l,p⟩,o.1 _ m _ p⟩
    exact ⟨.inr ⟨h,(D.clean _ _ p).1⟩,(D.clean _ _ p).2.1⟩
  · rintro i j (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨j,.inl ⟨zero_eq H p l,q,rfl⟩⟩
    obtain ⟨r,k⟩ := D.total _ q
    exact ⟨r,.inr ⟨one_eq H p h,k⟩⟩
  · intro r t
    by_cases p : Mem V r a
    · exact ⟨z,r,.inl ⟨rfl,p,rfl⟩⟩
    obtain ⟨j,q⟩ := D.cover _ t p
    exact ⟨w,j,.inr ⟨rfl,q⟩⟩
  have high {j r s} (p : Mem V j a) (q : R r s) : Mem V j s := (D.clean _ _ q).2.2 _ p
  rintro i j r p t u s q
  rcases p with ⟨rfl,p,rfl⟩|⟨rfl,p⟩ <;> rcases q with ⟨rfl,q,rfl⟩|⟨rfl,q⟩
  · exact ⟨(and_iff_right rfl).symm,by
      simp only [Thin.Index.Before,Canonical.irreflexive H t,false_or,true_and]⟩
  · have t := high p q
    exact ⟨iff_of_false (fun e => Canonical.irreflexive H _ (e ▸ t)) (fun e => ne e.1),
      iff_of_true t (.inl lt)⟩
  · have t := high q p
    have d := o.2 _ (D.clean _ _ p).2.1
    exact ⟨iff_of_false (fun e => Canonical.irreflexive H _ (e ▸ t)) (fun e => ne e.1.symm),
      iff_of_false (fun e => Canonical.irreflexive H _ (d _ t _ e))
        (fun e => ne (e.resolve_left (l _)).1.symm)⟩
  obtain ⟨a,b⟩ := D.cmp _ _ p _ _ q
  exact ⟨a.trans (and_iff_right rfl).symm,b.trans (by
    simp only [Thin.Index.Before,Canonical.irreflexive H t,false_or,true_and])⟩

end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b c : S.Obj} {R : S.Obj → S.Obj → Prop}
include M

theorem stretch (D : Stretch P a b c R) (m : Mem P a c) (ob : Head.Ord P b) (o : Head.Ord P c) :
    Thin.Index.Plus P a b c := by
  obtain ⟨_,h⟩ := D.operation M.head m o
  exact M.realize h (PairLex.member_ord o m) ob o

#print axioms stretch
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
