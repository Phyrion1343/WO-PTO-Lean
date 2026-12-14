import OneYTruth.Gap.NameFold

/-! # Powers by induction on the external dimension -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}

variable {m : ℕ}
namespace Alphabet
variable (D : Alphabet C a) (F : Fold C m b)

include D F
theorem product_fold (p : Thin.Index.Times T b a c) : Nonempty (Fold C (m+1) c) := by
  obtain ⟨B⟩ := PacketTower.chart p
  let R := fun x e u => ∃ i j, Thin.Index.Row T B.graph i j x ∧ D.Cons F i j e u
  refine ⟨⟨R,?_,?_,?_,?_⟩⟩
  · intro x h
    obtain ⟨i,j,d⟩ := B.onto x h
    obtain ⟨e,u,r⟩ := D.cons_total F (B.clean.typed d).1.1 (B.clean.typed d).1.2
    exact ⟨e,u,_,_,d,r⟩
  · rintro x y e f u v _ _ l ⟨i,j,h,s⟩ ⟨a,b,t,r⟩
    exact D.cons_strict F (B.clean.typed h).1.1 (B.clean.typed h).1.2
      (B.clean.typed t).1.1 (B.clean.typed t).1.2 ((B.cmp _ _ _ h _ _ _ t).2.mp l) s r
  · rintro x e f u v _ ⟨i,j,h,s⟩ ⟨a,b,t,r⟩
    obtain ⟨rfl,rfl⟩ := (B.cmp _ _ _ h _ _ _ t).1.mp rfl
    exact D.cons_unique F (B.clean.typed h).1.1 (B.clean.typed h).1.2 s r
  intro X Γ x e u t h
  let old := fun v : Old V => v.val
  let y := (Coding.Computed.new C Γ).fst old
  let z := Coding.Computed.new C (up Γ old)
  refine Coding.Computed.ex (C := C) (P := fun t i => ∃ j, Thin.Index.Row T B.graph i j (x t) ∧
    D.Cons F i j e (u t)) ?_
  exact Coding.Computed.ex (C := C) (P := fun (t : X × Old V) j =>
      Thin.Index.Row T B.graph (C.read t.2) j (x t.1) ∧ D.Cons F (C.read t.2) j e (u t.1))
    ((Coding.Computed.row _ y z ((t.fst old).fst old)).and
     (D.cons_read F _ _ y z (fun i => ((h i).fst old).fst old)))

noncomputable def bit (H : HeadData V) (e : Bool) := if e then bump H (zNum H) else zNum H

theorem score (l : m ≤ k) : Nonempty (Score C k true b a) := by
  letI := numOrder H
  let cut := fun v : Index H k => fun i : Fin (m+1) =>
    ofLex (ofLex v).2 (i.castLE (Nat.succ_le_succ l))
  let R := fun i j v => ∃ e, (ofLex v).1 = bit H e ∧ D.Cons F i j e (cut v)
  refine ⟨⟨R,twoN H,?_,?_,?_⟩⟩
  · intro i j h
    obtain ⟨e,u,t⟩ := D.cons_total F h.1 h.2
    let w := fun r : Fin (k+1) => if a : r.val < m+1 then u ⟨r.val,a⟩ else zero H
    let v : Index H k := toLex (bit H e,toLex w)
    have m : cut v = u := by
      funext i
      change w (i.castLE _) = u i
      unfold w
      exact dif_pos i.isLt
    refine ⟨v,?_,e,rfl,m.symm ▸ t⟩
    change cast H (bit H e) < _
    cases e
    · exact (show cast H (zNum H) < cast H (bump H (zNum H)) from bump_gt H _).trans
        (show cast H (bump H (zNum H)) < cast H (twoN H) from bump_gt H _)
    exact bump_gt H _
  · rintro i j t s u v p q h ⟨e,a,b⟩ ⟨f,c,d⟩
    apply Prod.Lex.lt_iff.mpr
    rcases D.cons_strict F p.1 p.2 q.1 q.2 h b d with ⟨rfl,rfl⟩|⟨rfl,n,g,r⟩
    · left
      change (ofLex u).1 < (ofLex v).1
      rw [a,c]
      exact bump_gt H _
    refine .inr ⟨a.trans c.symm,n.castLE (Nat.succ_le_succ l),?_,r⟩
    intro j k
    have u : j.val < n.val := k
    exact g ⟨j.val,lt_trans u n.isLt⟩ u
  intro X Γ i j v p q h
  refine Def.any H.carrier ?_
  intro e
  exact ((Def.eq (V := V) h.first (Term.const (bit H e).val)).congr fun _ =>
    Subtype.ext_iff.symm).and (D.cons_read F e _ p q (fun r => h.rest _))

end Alphabet

theorem fold_zero (C : Coding H T) (l : Thin.Index.One T b) : Nonempty (Fold C 0 b) := by
  obtain ⟨z,v,s⟩ := l
  refine ⟨⟨fun _ e _ => e = false,fun _ _ => ⟨false,Fin.elim0,rfl⟩,?_,?_,?_⟩⟩
  · intro x y e f u w _ t m
    rcases (s _).mp t with rfl|rfl <;> exact (v _ m).elim
  · exact fun _ h t => ⟨h.trans t.symm,Subsingleton.elim _ _⟩
  · intro X Γ x e u h _
    have d := h.eq h
    cases e
    · exact d.congr fun _ => iff_of_true rfl rfl
    exact d.neg.congr fun _ => iff_of_false (fun u => u rfl) (by decide)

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

variable {a b : S.Obj}
include M

theorem power (q : Query S C) (o : Head.Ord P a) (D : Alphabet C a) (m : ℕ) (l : m ≤ k+1) :
    ∃ b, Thin.Index.Power P m a b ∧ Head.Ord P b ∧ Nonempty (Fold C m b) := by
  induction m with
  | zero =>
    obtain ⟨b,s⟩ := PacketTower.one M.head
    exact ⟨b,⟨o,s⟩,one_ord s,fold_zero C s⟩
  | succ m ih =>
    obtain ⟨b,p,r,⟨F⟩⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨u⟩ := D.score F (Nat.le_of_succ_le_succ l)
    obtain ⟨c,h⟩ := M.operation q r o u
    exact ⟨c,⟨b,p,h⟩,h.2.2.1,D.product_fold F h⟩

#print axioms power
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
