import OneYTruth.Gap.PacketMin

/-! Derivation of transitivity and nesting from the actual history
clause, including at nonstandard indices. The induction tests inspect
only the first two fields of each row. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {f : X → U} {P : X × U → Prop}
  {i j c g z a b v t w s : U}

def AtLevel (V : ℕ → U → U → Prop) (g i a : U) :=
  ∃ p m n, Mem V p g ∧ Graph.Pair V p i m ∧ Graph.Pair V m a n

theorem atLevel (H : HeadData V) (g : U) (t : Term Γ f)
    (q : Def V (up Γ id) P) :
    Def V Γ (fun x => ∃ a, AtLevel V g (f x) a ∧ P (x,a)) := by
  obtain ⟨u,hu⟩ := parts H g
  obtain ⟨v,hv⟩ := parts H u
  let i := Term.snd Γ (id : U → U)
  let m := Term.snd (up Γ (id : U → U)) (id : U → U)
  let d := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  have k := exists_mem (Term.const v) (q.and
    (exists_mem (Term.const u) ((exists_mem (Term.const g)
      (pair (V:=V) d ((t.fst id).fst id |>.fst id) (m.fst id))).and
      (exists_mem (Term.const v) (pair (V:=V) (m.fst id) ((i.fst id).fst id) d)))))
  apply k.congr
  intro x
  constructor
  · rintro ⟨a,_,pa,m,_,⟨p,pg,pm⟩,n,_,mn⟩
    exact ⟨a,⟨p,m,n,pg,pm,mn⟩,pa⟩
  · rintro ⟨a,⟨p,m,n,pg,pm,mn⟩,pa⟩
    have mm := (hu _ pg _ _ pm).2
    obtain ⟨ma,mb⟩ := hv _ mm _ _ mn
    exact ⟨a,ma,pa,m,mm,⟨p,pg,pm⟩,n,mb,mn⟩

structure Family (V : ℕ → U → U → Prop) (c g z : U) (L : U → U) : Prop where
  run : Levels.History.Runs V c g z
  rows : ∀ i, Levels.Through V c i → ∃ v t, Levels.Row V g i (L i) v t

theorem family (H : HeadData V) (h : Levels.History.Runs V c g z) :
    ∃ L, Family V c g z L := by
  classical
  choose L v t row using fun i (m : Levels.Through V c i) => h.2.2.1 i m
  refine ⟨fun i => if m : Levels.Through V c i then L i m else H.height,h,fun i m => ?_⟩
  rw [dif_pos m]
  exact ⟨_,_,row _ m⟩

namespace Family
variable {L : U → U} (D : Family V c g z L)
include D

theorem unique (r : Levels.Row V g i a v t) : a = L i := by
  have e := D.run.2.2.2.1 _ _ _ _ r
  obtain ⟨_,_,q⟩ := D.rows _ e.1
  exact (e.2.1 _ _ _ q).1.symm

theorem iff (m : Levels.Through V c i) : AtLevel V g i a ↔ a = L i := by
  constructor
  · rintro ⟨p,u,n,h,r,k⟩
    obtain ⟨j,b,w,s,_,e⟩ := D.run.2.1 _ h
    obtain ⟨u',n',f,b',s'⟩ := e
    obtain ⟨rfl,rfl⟩ := r.injective f
    obtain ⟨rfl,rfl⟩ := k.injective b'
    exact D.unique (i:=i) (v:=w) (t:=s) ⟨p,h,u,n,r,k,s'⟩
  · rintro rfl
    obtain ⟨_,_,p,h,u,n,r,k,_⟩ := D.rows _ m
    exact ⟨p,u,n,h,r,k⟩

theorem process (H : HeadData V) {Q : U → U → Prop}
    (q : Def V (up {id} id) (fun x : U × U => Q x.1 x.2))
    (step : ∀ i, Levels.Through V c i → (∀ j, Mem V j i → Q j (L j)) → Q i (L i)) :
    ∀ i, Levels.Through V c i → Q i (L i) := by
  have d := atLevel H g ident q
  intro i m
  obtain ⟨a,h,b⟩ := induction H D.run.1 d (fun j n ih => by
    refine ⟨L j,(D.iff n).mpr rfl,step j n ?_⟩
    intro k l
    obtain ⟨u,p,t⟩ := ih k l
    exact (D.iff (.inl (n.down D.run.1 l))).mp p ▸ t) _ m
  exact (D.iff m).mp h ▸ b

theorem step (H : HeadData V) (m : Levels.Through V c i) (u : Levels.Before V j i)
    (tr : Head.Trans V (L j)) :
    Levels.History.Step V (L j) (L i) ∧
      ∀ x, Mem V x (L i) → ∀ y, Mem V y x → Mem V y (L j) := by
  obtain ⟨_,_,p⟩ := D.rows _ m
  obtain ⟨_,_,b⟩ := D.rows _ (.inl (m.down D.run.1 u.1))
  have f := (D.run.2.2.2.1 _ _ _ _ p).2.2.2.2.2 _ u _ _ _ b
  refine ⟨Levels.History.Step.of_def H tr (D.run.2.2.2.1 _ _ _ _ b).2.2.1 f,?_⟩
  intro x h y l
  obtain ⟨_,_,_,k⟩ := f.1 _ h
  exact ((k _).mp l).1

theorem trans (H : HeadData V) :
    ∀ i, Levels.Through V c i → Head.Trans V (L i) := by
  apply D.process H (Q := fun _ a => Head.Trans V a) (trans_set (Term.snd _ _))
  intro i m ih x h y l
  obtain ⟨_,_,p⟩ := D.rows i m
  obtain ⟨_,_,_,e,r,_⟩ := D.run.2.2.2.1 _ _ _ _ p
  by_cases u : Levels.Vacant V i
  · exact (e u _ h).elim
  by_cases b : ∃ j, Levels.Before V j i
  · obtain ⟨j,w⟩ := b
    obtain ⟨s,t⟩ := D.step H m w (ih j w.1)
    exact s.sub H (t _ h _ l)
  obtain ⟨j,k,a,v,t,z,hx⟩ := (r ⟨u,b⟩ x).mp h
  obtain rfl := D.unique z
  exact (r ⟨u,b⟩ y).mpr ⟨j,k,_,v,t,z,ih j k _ hx _ l⟩

theorem nested (H : HeadData V) (i j : U) (l : Mem V i j) (m : Levels.Through V c j)
    (x : U) (h : Mem V x (L i)) : Mem V x (L j) := by
  let Q := fun y b => Mem V i y → Mem V x b
  have defn : Def V (up {id} id) (fun z : U × U => Q z.1 z.2) :=
    (Def.mem (Term.const i) (ident.fst id)).imp (Def.mem (Term.const x) (Term.snd _ _))
  apply D.process H (Q:=Q) defn _ j m l
  intro y n ih iy
  obtain ⟨_,_,p⟩ := D.rows _ n
  obtain ⟨_,_,_,_,r,_⟩ := D.run.2.2.2.1 _ _ _ _ p
  by_cases b : ∃ w, Levels.Before V w y
  · obtain ⟨w,v⟩ := b
    have tr := D.trans H w (.inl (n.down D.run.1 v.1))
    apply (D.step H n v tr).1.sub H
    rcases v.2 _ iy with a|rfl
    · exact ih _ v.1 a
    · exact h
  obtain ⟨v,t,e⟩ := D.rows i (.inl (n.down D.run.1 iy))
  exact (r ⟨fun f => f _ iy,b⟩ _).mpr ⟨i,iy,_,v,t,e,h⟩

end Family
#print axioms Family.trans
#print axioms Family.nested
end OmegaY.PTO.Gap.Thin.PacketTower
