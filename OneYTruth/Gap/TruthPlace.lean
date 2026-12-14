import OneYTruth.Gap.PartialPlace

/-!
# Existence and placement of the internal truth set

Work inside a transitive search level r containing omega, the domain
and the valuation set. For any two parameters one may perform three
more ordinary Def steps below r. The union of the compatible partial
tables in r is an object of its immediate successor. Separation and
regularity prove that every formula has a local table in r, including
formulas of nonstandard internal depth.
-/
namespace OmegaY.PTO.Gap.Thin.Truth
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f t b z c r s p u x y n : U}

namespace Partial
variable (H : HeadData V) (tr : Head.Trans V r) (space : Space V r)
    (w : Mem V H.omega r) (ma : Mem V a r) (md : Mem V d r)

def available : Formula := .and (bel 0 13) (HeadTest.form testNode)

theorem available_small : Matrix true available := .both (.mem _ _) (HeadTest.small _)
theorem available_fresh : ¬available.free false 2 :=
  fun h => h.elim (by simp [bel,free]) (HeadTest.fresh testNode)

include H tr w ma md in
theorem bad_nodes (u : U) :
    ∃ bad, ∀ f, Mem V f bad ↔ Mem V f u ∧ ¬Supplied V a d r f := by
  let σ := update (update (update (update (fun _ => H.omega) 13 r) 24 a) 25 d) 1 u
  obtain ⟨s,h⟩ := separate H _ (.neg available_small) available_fresh σ
  refine ⟨s,fun f => (h f).trans (and_congr Iff.rfl (not_congr ?_))⟩
  change (Mem V f r ∧ EdgeCode.Sat V (HeadTest.form testNode) (update σ 0 f)) ↔
    Supplied V a d r f
  let A : Inside V r := ⟨a,ma⟩
  let D : Inside V r := ⟨d,md⟩
  let B := Inside.passage H tr w
  have eq (m : Mem V f r) :
      EdgeCode.Sat V (HeadTest.form testNode) (update σ 0 f) ↔
        ∃ b t : Inside V r, Mem V f b.val ∧ Part (inner V r) A D b t := by
    let ρ : ℕ → Inside V r := update (update (update (fun _ => ⟨H.omega,w⟩) 8 A) 9 D) 0 ⟨f,m⟩
    have fit : ∀ j, update σ 0 f (HeadTest.slot j) = (ρ j).val := by
      intro j
      by_cases e : j = 0
      · subst j; rfl
      by_cases v : j = 1
      · subst j; rfl
      by_cases l : j = 8
      · subst j; rfl
      by_cases q : j = 9
      · subst j; rfl
      simp (disch := omega) only [σ,ρ,HeadTest.slot,if_neg e,if_neg v,update_of_ne]
    exact (form_inner (σ := ρ) (τ := update σ 0 f) (p := r) node_matrix
      (by simp [σ]) fit).trans testNode_real
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨b,t,l,q⟩ := (eq m).mp e
    exact ⟨_,_,b.property,t.property,l,(B.part H A D b t).mp q⟩
  rintro ⟨b,t,e,q,m,h⟩
  let X : Inside V r := ⟨b,e⟩
  let Y : Inside V r := ⟨t,q⟩
  exact ⟨tr _ e _ m,(eq (tr _ e _ m)).mpr ⟨X,Y,m,(B.part H A D X Y).mpr h⟩⟩

include H space w ma md in
theorem extend (mf : Mem V f r) (mb : Mem V b r) (mt : Mem V t r)
    (h : Part V a d b t) (shape : Good V b f) : Supplied V a d r f := by
  by_cases p : Mem V f b
  · exact ⟨_,_,mb,mt,p,h⟩
  obtain ⟨u,l,q⟩ := ((space.room H).closed H).add _ _ mb mf
  obtain ⟨s,k,g⟩ := space.grow H w ma md mt mf
  exact ⟨u,s,l,k,(q _).mpr (.inr rfl),h.grow H p shape q g⟩

include H tr space w ma md in
theorem climb (tree : Tree V u) (m : Mem V f u)
    (four : ∀ x, Mem V x u → Parse.Descent.Path V 4 f x → Supplied V a d r x)
    (six : ∀ x, Mem V x u → Parse.Descent.Path V 6 f x → Supplied V a d r x) :
    Supplied V a d r f := by
  obtain ⟨n,p,l,k⟩ := tree _ m
  have form : Well V f n := ⟨k.arity,u,m,tree⟩
  obtain ⟨f',_,e,_,_⟩ := Inside.room_syntax H tr w (space.room H) form
  have mf : Mem V f r := e ▸ f'.property
  have room := space.room H
  rcases k with ⟨k,h⟩|⟨k,y,s⟩|⟨k,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨k,y,s,m',l'⟩
  · obtain ⟨z,mu,empty⟩ := H.least.1.1
    have mz := tr _ w _ mu
    have ok : Part V a d z z := ⟨fun _ t => (empty _ t).elim,
      fun _ t => (empty _ t).elim,fun _ _ _ t => (empty _ t).elim⟩
    exact extend H space w ma md mf mz mz ok ⟨n,p,l,.inl ⟨k,h⟩⟩
  · obtain ⟨b,t,mb,mt,h,g⟩ := four _ y (k.down (i := 0) rfl)
    exact extend H space w ma md mf mb mt g ⟨n,p,l,.inr (.inl ⟨k,h,s⟩)⟩
  · obtain ⟨b,t,mb,mt,h,g⟩ := six _ mi (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inl rfl) rfl))
    obtain ⟨c,s,mc,ms,v,w'⟩ := six _ mj (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inr rfl) rfl))
    obtain ⟨x,mx,r⟩ := room.join H mb mc
    obtain ⟨z,mz,y⟩ := room.join H mt ms
    exact extend H space w ma md mf mx mz (g.merge H w' r y)
      ⟨n,p,l,.inr (.inr (.inl ⟨k,i,j,q,⟨(r _).mpr (.inl h),ai⟩,(r _).mpr (.inr v),aj⟩))⟩
  obtain ⟨b,t,mb,mt,h,g⟩ := four _ m' (k.down (i := 0) rfl)
  exact extend H space w ma md mf mb mt g ⟨n,p,l,.inr (.inr (.inr ⟨k,y,s,h,l'⟩))⟩

include H tr space w ma md in
theorem supplied (h : Well V f n) : Supplied V a d r f := by
  obtain ⟨_,u,m,t⟩ := h
  obtain ⟨bad,sep⟩ := bad_nodes H tr w ma md u
  by_contra no
  apply Parse.Descent.no_descent H bad ⟨f,(sep _).mpr ⟨m,no⟩⟩
  intro z l
  obtain ⟨q,k⟩ := (sep _).mp l
  by_contra fail
  apply k
  apply climb H tr space w ma md t q
  · intro x m p
    exact Classical.byContradiction fun j => fail (.inl ⟨x,(sep _).mpr ⟨m,j⟩,p⟩)
  intro x m p
  exact Classical.byContradiction fun j => fail (.inr ⟨x,(sep _).mpr ⟨m,j⟩,p⟩)

end Partial

theorem placed (H : HeadData V) (step : Step V r s) (space : Partial.Space V r)
    (w : Mem V H.omega r) (ma : Mem V a r) (md : Mem V d r) (dom : Val.Domain V a d) :
    ∃ t, Mem V t s ∧ RowTest V a d t := by
  obtain ⟨t,l,h⟩ := Partial.joined H step w ma md
  exact ⟨t,l,h.row H dom (fun _ _ e => Partial.supplied H step.tr space w ma md e)⟩

#print axioms Partial.bad_nodes
#print axioms Partial.supplied
#print axioms placed
end OmegaY.PTO.Gap.Thin.Truth
