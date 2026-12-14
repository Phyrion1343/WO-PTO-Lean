import OneYTruth.Gap.PacketWord

/-! A whole earlier cut embeds before a single row of a later grid. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V} {k : ℕ} {N : Num V}

theorem word_exists (H : HeadData V) (k : ℕ) :
    ∃ w, GridFormula.Word V (List.replicate k H.height) w := by
  induction k with
  | zero =>
    obtain ⟨z,_,e⟩ := zero H
    exact ⟨z,e⟩
  | succ k ih =>
    obtain ⟨t,v⟩ := ih
    obtain ⟨w,e⟩ := Levels.History.pair_exists H H.height t
    rw [List.replicate_succ]
    exact ⟨w,H.height,t,e,.inr rfl,v⟩

theorem Data.rank (D : Data H k N) (l : U) (h : Mem V l N.val ∨ l = N.val)
    {w : U} (v : GridFormula.Word V (List.replicate k H.height) w) :
    ∃ x i, Mem V i D.d ∧ Graph.Pair V x l w ∧ Graph.Entry V D.f x i := by
  obtain ⟨x,r⟩ := Levels.History.pair_exists H l w
  obtain ⟨i,p,_⟩ := D.grid.2.2.2.2.1 x ⟨l,w,r,h,v⟩
  exact ⟨x,i,(D.grid.2.2.2.2.2.1 _).mpr ⟨x,p⟩,r,p⟩

theorem before_row (D : Data H k N) (pw : Index.Power V k H.height b)
    (op : Index.Times V b l c) (m : Mem V l N.val) :
    ∃ i, Mem V i D.d ∧ Below V c i ∧
      ∀ x y w, GridFormula.Word V (List.replicate k H.height) w →
        Graph.Pair V x N.val w → Graph.Entry V D.f x y → Mem V i y := by
  obtain ⟨A⟩ := chart op
  obtain ⟨B⟩ := decode H pw
  obtain ⟨w,hw⟩ := word_exists H k
  obtain ⟨x,i,mi,px,ri⟩ := D.rank l (.inl m) hw
  have cmp := D.grid.2.2.2.2.2.2
  refine ⟨i,mi,?_,fun y j v _ py rj =>
    (cmp _ _ _ _ ⟨ri,rj⟩).2.mp ⟨l,w,N.val,v,px,py,.inl m⟩⟩
  obtain ⟨s,hs⟩ := parts H D.f
  obtain ⟨t,ht⟩ := parts H s
  let R := fun z y => ∃ n, Mem V n l ∧ ∃ j, Mem V j b ∧ ∃ u, Mem V u s ∧
    ∃ v, Mem V v t ∧ Index.Row V A.graph n j z ∧ B.read j v ∧
      Graph.Pair V u n v ∧ Graph.Entry V D.f u y
  have rel : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    let G := up ({id} : Set (U → U)) (id : U → U)
    let n := (((Term.snd G (id : U → U)).fst (id : U → U)).fst (id : U → U)).fst (id : U → U)
    let j := ((Term.snd (up G id) (id : U → U)).fst (id : U → U)).fst (id : U → U)
    let u := (Term.snd (up (up G id) id) (id : U → U)).fst (id : U → U)
    let v := Term.snd (up (up (up G id) id) id) (id : U → U)
    exact exists_mem (Term.const l) (exists_mem (Term.const b) (exists_mem (Term.const s)
      (exists_mem (Term.const t) ((row H A.graph n j
        (((((ident.fst id).fst id).fst id).fst id).fst id)).and ((B.small j v).and
        ((pair u n v).and (Def.entry (Term.const D.f) u
          (((((Term.snd {id} id).fst id).fst id).fst id).fst id))))))))
  apply emb H A.ord (PairLex.member_ord D.grid.2.2.1 mi) R rel
  · intro z mz
    obtain ⟨n,j,r⟩ := A.onto _ mz
    obtain ⟨mn,mj⟩ := (A.clean.typed r).1
    obtain ⟨v,hv,k⟩ := B.total _ mj
    obtain ⟨u,y,_,pu,ry⟩ := D.rank n (.inl (D.grid.1.1 _ m _ mn)) hv
    have e := (cmp _ _ _ _ ⟨ry,ri⟩).2.mp ⟨n,v,l,w,pu,px,.inl mn⟩
    obtain ⟨p,mp,hp⟩ := ry
    have mu := (hs _ mp _ _ hp).1
    exact ⟨y,e,n,mn,j,mj,u,mu,v,(ht _ mu _ _ pu).2,r,k,pu,p,mp,hp⟩
  · rintro z z' h _ y y' ⟨n,_,j,_,u,_,v,_,r,q,p,f⟩ ⟨n',_,j',h',u',_,v',_,r',q',p',f'⟩
    refine (cmp _ _ _ _ ⟨f,f'⟩).2.mp ⟨n,v,n',v',p,p',?_⟩
    rcases (A.cmp _ _ _ r _ _ _ r').2.mp h with e|⟨e,hj⟩
    · exact .inl e
    exact .inr ⟨e,B.mono hj h' q q'⟩

#print axioms before_row
end OmegaY.PTO.Gap.Thin.PacketTower
