import OneYTruth.Gap.NameTick

/-! # Defining and verifying the right endpoints of the clock intervals -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

open PacketTower
namespace Tick
variable (H : HeadData V) (A : PacketTower.Chart V true w d b)
  (B : PacketTower.Chart V false s b c)
include H

theorem visit_small (o : U) : Small₃ V (fun i j r => Visit A B j o i r) := by
  intro X Γ f g u p q l
  have t := exists_mem (Term.const b)
    ((row H A.graph (p.fst id) (q.fst id) (Term.snd _ _)).and
      (row H B.graph (Term.const o) (Term.snd _ _) (l.fst id)))
  exact t.congr fun _ => ⟨fun ⟨l,_,r⟩ => ⟨l,r⟩,
    fun ⟨l,m,n⟩ => ⟨l,(A.clean.typed m).2,m,n⟩⟩

omit H in
theorem typed (p : Visit A B z o i r) : Mem V i d ∧ Mem V z w ∧ Mem V r c := by
  obtain ⟨l,a,b⟩ := p
  exact ⟨(A.clean.typed a).1.1,(A.clean.typed a).1.2,(B.clean.typed b).2⟩

theorem cut_def (z o : U) : Small₂ V (Cut A B z o) := by
  intro X Γ f g p q
  let S := fun (u : X × U) => (∃ x, Visit A B z o (f u.1) x ∧ Mem V u.2 x) ∨
    ∃ j, Line A B o (f u.1) j u.2
  let k := (Term.snd Γ (id : U → U)).fst (id : U → U)
  let l := Term.snd (up Γ (id : U → U)) (id : U → U)
  let I := (p.fst (id : U → U)).fst (id : U → U)
  have h : Def V (up Γ id) S := by
    have a := exists_mem (.const c) ((visit_def H A B z o I l).and (Def.mem k l))
    have b := exists_mem (.const w) (visit_small H A B o I l k)
    refine (a.or b).congr ?_
    intro u
    constructor
    · rintro (⟨x,_,h⟩|⟨x,_,h⟩)
      · exact .inl ⟨x,h⟩
      exact .inr ⟨x,h⟩
    rintro (⟨x,m,r⟩|⟨j,m⟩)
    · exact .inl ⟨x,(typed A B m).2.2,m,r⟩
    exact .inr ⟨j,(typed A B m).2.1,m⟩
  have a := forall_mem q ((Def.mem (Term.snd _ id) (Term.const c)).and h)
  have b := forall_mem (Term.const c) (h.imp (Def.mem (Term.snd _ id) (q.fst id)))
  refine (Def.and (Def.mem p (.const d)) (a.and b)).congr ?_
  intro x
  exact and_congr Iff.rfl ⟨fun ⟨m,n⟩ v => ⟨m _,fun ⟨h,l⟩ => n _ h l⟩,fun h =>
    ⟨fun v => (h v).mp,fun v m l => (h v).mpr ⟨m,l⟩⟩⟩

theorem cut_unique {u : U} (h : Cut A B z o i x) (t : Cut A B z o i u) : x = u :=
  Canonical.ext H _ _ (fun r => (h.2 r).trans (t.2 r).symm)

theorem span (h : Visit A B z o i x) (t : Cut A B z o i y)
    (e : Thin.Index.Zero V z) (u : Thin.Index.One V o) :
    Mem V x y ∧ Stretch V x w y (Line A B o i) := by
  have mem := (typed A B h).2.2
  refine ⟨(t.2 x).mpr ⟨mem,.inr ⟨z,h⟩⟩,line_def H A B o i,?_,?_,?_,?_⟩
  · intro j r m
    obtain ⟨_,k,l⟩ := typed A B m
    refine ⟨k,(t.2 _).mpr ⟨l,.inr ⟨j,m⟩⟩,?_⟩
    exact smaller H (PairLex.member_ord B.ord l) (PairLex.member_ord B.ord mem)
      (fun d => e _ (((same H A B m h).2.mp d).resolve_left (Canonical.irreflexive H _)).2)
  · exact fun _ m => locate A B t.1 m u
  · intro r p d
    rcases ((t.2 _).mp p).2 with ⟨a,v,l⟩|m
    · obtain rfl := (same H A B v h).1.mpr ⟨rfl,rfl⟩
      exact (d l).elim
    exact m
  intro j r p v s q
  obtain ⟨a,b⟩ := same H A B p q
  exact ⟨a.trans (and_iff_right rfl),b.trans (by
    simp only [Thin.Index.Before,Canonical.irreflexive H i,false_or,true_and])⟩

#print axioms span
#print axioms cut_def
end Tick
end OmegaY.PTO.Gap.Thin.HeadClock
