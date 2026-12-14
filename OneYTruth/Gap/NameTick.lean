import OneYTruth.Gap.NameInterval

/-! # Clock intervals in the two global charts -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

open PacketTower
namespace Tick
variable (H : HeadData V) (A : PacketTower.Chart V true w d b)
  (B : PacketTower.Chart V false s b c)

def Visit (z o i r : U) := ∃ l, Thin.Index.Row V A.graph i z l ∧
  Thin.Index.Row V B.graph o l r

def Line (o i j r : U) := Visit A B j o i r

include H
theorem line_def (o i : U) : Small₂ V (Line A B o i) := by
  intro X Γ f g p q
  have t := exists_mem (Term.const b)
    ((row H A.graph (Term.const i) (p.fst id) (Term.snd _ _)).and
      (row H B.graph (Term.const o) (Term.snd _ _) (q.fst id)))
  exact t.congr fun _ => ⟨fun ⟨l,_,r⟩ => ⟨l,r⟩,
    fun ⟨l,m,n⟩ => ⟨l,(A.clean.typed m).2,m,n⟩⟩

theorem visit_def (z o : U) : Small₂ V (Visit A B z o) := by
  intro X Γ f g p q
  have t := exists_mem (Term.const b)
    ((row H A.graph (p.fst id) (Term.const z) (Term.snd _ _)).and
      (row H B.graph (Term.const o) (Term.snd _ _) (q.fst id)))
  exact t.congr fun _ => ⟨fun ⟨l,_,r⟩ => ⟨l,r⟩,
    fun ⟨l,m,n⟩ => ⟨l,(A.clean.typed m).2,m,n⟩⟩

omit H in
theorem locate (m : Mem V i d) (a : Mem V j w) (e : Thin.Index.One V o) :
    ∃ r, Visit A B j o i r := by
  obtain ⟨l,h⟩ := A.total i j ⟨m,a⟩
  obtain ⟨r,t⟩ := B.total o l (.inr ⟨e,(A.clean.typed h).2⟩)
  exact ⟨r,l,h,t⟩

theorem same {u : U} (p : Visit A B z o i x) (t : Visit A B j o u y) :
    (x = y ↔ i = u ∧ z = j) ∧ (Mem V x y ↔ Thin.Index.Before V i z u j) := by
  obtain ⟨l,r,f⟩ := p
  obtain ⟨m,s,g⟩ := t
  obtain ⟨a,b⟩ := B.cmp _ _ _ f _ _ _ g
  obtain ⟨d,e⟩ := A.cmp _ _ _ r _ _ _ s
  exact ⟨a.trans ((and_iff_right rfl).trans d),b.trans (by
    simp only [Thin.Index.Before,Canonical.irreflexive H o,false_or,true_and,e])⟩

theorem pre (_e : Thin.Index.Zero V z) (t : Thin.Index.One V o)
    (h : Visit A B z o i x) (p : Mem V r c) (q : ¬Mem V r x) :
    ∃ k j, Visit A B j o k r ∧ ¬ Mem V k i := by
  obtain ⟨l,a,b⟩ := h
  obtain ⟨u,v,m⟩ := B.onto _ p
  have d := mt (B.cmp _ _ _ m _ _ _ b).2.mpr q
  rcases (B.clean.typed m).1 with k|k
  · exact (d (.inl (zero_in_one H k.1 t))).elim
  obtain rfl := one_eq H k.1 t
  obtain ⟨w,j,n⟩ := A.onto _ k.2
  exact ⟨w,j,⟨v,n,m⟩,fun k => d (.inr ⟨rfl,(A.cmp _ _ _ n _ _ _ a).2.mpr (.inl k)⟩)⟩

def Cut (z o i y : U) :=
  Mem V i d ∧ ∀ r, Mem V r y ↔ Mem V r c ∧
    ((∃ x, Visit A B z o i x ∧ Mem V r x) ∨ ∃ j, Line A B o i j r)

theorem bound (u : Visit A B z o i x) (e : Thin.Index.Zero V z) (t : Thin.Index.One V o)
    (od : Head.Ord V d) :
    ∃ y, Levels.Through V c y ∧ Cut A B z o i y := by
  obtain ⟨l,a,b⟩ := u
  have h : Visit A B z o i x := ⟨l,a,b⟩
  obtain ⟨mi,mz⟩ := (A.clean.typed a).1
  obtain ⟨j,v,f⟩ := PacketTower.succ H od mi
  have forward (r) (p : Mem V r c) (q : ¬Mem V r x) :=
    pre H A B e t h p q
  rcases v with m|rfl
  · obtain ⟨y,r⟩ := locate A B m mz t
    obtain ⟨u',d,g⟩ := r
    have r : Visit A B z o j y := ⟨u',d,g⟩
    refine ⟨y,.inl (B.clean.typed g).2,mi,fun v => ?_⟩
    constructor
    · intro m
      have p := B.ord.1 _ (B.clean.typed g).2 _ m
      refine ⟨p,?_⟩
      by_cases k : Mem V v x
      · exact .inl ⟨x,h,k⟩
      obtain ⟨u,l,a,n⟩ := forward v p k
      have k := ((same H A B a r).2.mp m).resolve_right (fun d => e _ d.2)
      have e' := (f.2 _ k).resolve_left n
      subst u
      exact .inr ⟨_,a⟩
    rintro ⟨_,⟨s,w,h⟩|⟨s,w⟩⟩
    · exact B.ord.2 _ (B.clean.typed g).2 _
        ((same H A B w r).2.mpr (.inl f.1)) _ h
    exact (same H A B w r).2.mpr (.inl f.1)
  refine ⟨_,.inr rfl,mi,fun v => ?_⟩
  constructor
  · intro p
    refine ⟨p,?_⟩
    by_cases k : Mem V v x
    · exact .inl ⟨x,h,k⟩
    obtain ⟨u,l,⟨w,h,q⟩,n⟩ := forward v p k
    have e' := (f.2 _ (A.clean.typed h).1.1).resolve_left n
    subst u
    exact .inr ⟨_,w,h,q⟩
  exact fun p => p.1

#print axioms bound
end Tick
end OmegaY.PTO.Gap.Thin.HeadClock
