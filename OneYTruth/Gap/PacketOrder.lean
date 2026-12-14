import OneYTruth.Gap.PacketNest

/-! Comparing certified ordinal computations. An embedding suffices for
inclusion when its graph is bounded definable. No choice of a set of
all embeddings and no external well-order assumption are used. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {f g u : X → U}
  {i j k a b c d x y z w s t : U}

def Below (V : ℕ → U → U → Prop) (a b : U) := ∀ i, Mem V i a → Mem V i b

theorem Below.lt (H : HeadData V) (h : Below V a b) (o : Head.Ord V b) (p : Head.Trans V a)
    (m : Mem V b c) : Mem V a c ∨ ¬ Head.Ord V c := by
  by_cases r : Head.Ord V c
  · left
    by_cases l : Mem V a b
    · exact r.1 _ m _ l
    exact (HeadClock.initial_eq H o p h l) ▸ m
  exact .inr r

theorem Below.down (H : HeadData V) (h : Below V a b) (o : Head.Ord V b) (p : Head.Trans V a)
    (q : Head.Ord V c) (m : Mem V b c) : Mem V a c :=
  (h.lt H o p m).resolve_right (not_not.mpr q)

theorem emb (H : HeadData V) (oa : Head.Ord V a) (ob : Head.Ord V b)
    (R : U → U → Prop) (d : Def V (up {id} id) (fun z : U × U => R z.1 z.2))
    (total : ∀ i, Mem V i a → ∃ y, Mem V y b ∧ R i y)
    (inc : ∀ i j, Mem V i j → Mem V j a → ∀ u v, R i u → R j v → Mem V u v) :
    Below V a b := by
  let good := fun i => ∀ y, Mem V y b → R i y → Below V i y
  have defn : Def V {id} good :=
    forall_mem (Term.const b) (d.imp
      (forall_mem (ident.fst id) (Def.mem (Term.snd _ _) ((Term.snd _ id).fst id))))
  have step (i : U) (m : Mem V i a) (h : ∀ j, Mem V j i → good j) : good i := by
    intro y my r j l
    obtain ⟨x,hx,t⟩ := total j (oa.1 _ m _ l)
    exact (h _ l _ hx t).down H (PairLex.member_ord ob hx) (oa.2 _ (oa.1 _ m _ l))
      (PairLex.member_ord ob my) (inc j i l m x y t r)
  have all (i : U) (m : Mem V i a) : good i := by
    by_contra n
    obtain ⟨j,l,b,q⟩ := minimal H oa defn.neg ⟨i,m,n⟩
    exact b (step j l fun k f => not_not.mp (q _ f))
  intro i m
  obtain ⟨y,my,h⟩ := total i m
  exact (all i m y my h).down H (PairLex.member_ord ob my) (oa.2 _ m) ob my

theorem row (H : HeadData V) (l : U) (p : Term Γ f) (q : Term Γ g) (r : Term Γ u) :
    Def V Γ (fun x => Index.Row V l (f x) (g x) (u x)) := by
  obtain ⟨w,e⟩ := parts H l
  have t := exists_mem (Term.const w) ((pair (V:=V) (Term.snd _ id) (p.fst id) (q.fst id)).and
    (Def.entry (Term.const l) (Term.snd _ id) (r.fst id)))
  apply t.congr
  intro x
  constructor
  · rintro ⟨z,_,h,i,m,j⟩
    exact ⟨i,m,z,h,j⟩
  · rintro ⟨i,m,z,h,j⟩
    exact ⟨z,(e _ m _ _ j).1,h,i,m,j⟩

theorem sub (l : Term Γ f) (r : Term Γ g) : Def V Γ (fun x => Below V (f x) (g x)) :=
  forall_mem l (Def.mem (Term.snd _ id) (r.fst id))

theorem compare (H : HeadData V) (o : Head.Ord V a) (p : Head.Ord V b) :
    Mem V a b ∨ a = b ∨ Mem V b a := by
  by_cases l : Mem V a b
  · exact .inl l
  by_cases r : Mem V b a
  · exact .inr (.inr r)
  by_cases h : Below V b a
  · exact .inr (.inl (HeadClock.initial_eq H o p.1 h r))
  unfold Below at h
  push Not at h
  obtain ⟨x,m,n,t⟩ := HeadClock.minDiff H h
  have v : Below V x a := fun _ q => t _ q (p.1 _ m _ q)
  have e := HeadClock.initial_eq H o (p.2 _ m) v n
  exact .inl (e.symm ▸ m)

theorem smaller (H : HeadData V) (o : Head.Ord V a) (p : Head.Ord V b)
    (l : ¬Mem V a b) : Below V b a := by
  rcases compare H o p with e|rfl|e
  · exact (l e).elim
  · exact fun _ h => h
  · exact o.1 _ e

theorem succ (H : HeadData V) {j : U} (o : Head.Ord V j) (h : Mem V i j) :
    ∃ z, Levels.Through V j z ∧ Levels.Before V i z := by
  by_cases l : ∃ u, Mem V u j ∧ Mem V i u
  · obtain ⟨z,m,k,e⟩ := minimal H o (Def.mem (Term.const i) ident) l
    refine ⟨z,.inl m,k,fun w n => ?_⟩
    by_cases d : Mem V w i
    · exact .inl d
    exact .inr (HeadClock.compareIn H o (o.1 _ m _ n) h d (e _ n))
  refine ⟨j,.inr rfl,h,fun w n => ?_⟩
  by_cases d : Mem V w i
  · exact .inl d
  exact .inr (HeadClock.compareIn H o n h d fun e => l ⟨w,n,e⟩)

#print axioms emb
#print axioms compare
end OmegaY.PTO.Gap.Thin.PacketTower
