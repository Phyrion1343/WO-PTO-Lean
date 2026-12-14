import OneYTruth.Gap.HullCatalog

/-!
# Every old object has an ordinal description

For formulas, the subset of a parsing certificate on which the
description fails is empty by regularity. For a finite assignment,
induction on its internal length suffices. The last induction is over
the head's ordinals and uses the least failure among certified rows.
-/
namespace OmegaY.PTO.Gap.Thin.HullCatalog
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock HullTriangle BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {s t : Old V} {x y u v : O H}


theorem covered_num {n : Old V} (p : Mem (part V) n (NatPlus.wObj H)) :
    Covered H n :=
  covered_ord (asOrd H n (PairLex.member_ord (ord H (omega H)) p))

theorem covered_node {f n q : Old V} {k : ℕ} (p : Parse.Node (part V) f n k q)
    (s : Parse.FiniteOrd (part V) n) (c : Covered H q) : Covered H f := by
  obtain ⟨b,t,l,r,g⟩ := p
  obtain ⟨z,m,h⟩ := Check.in_omega H k
  have e : z = t.val := Check.unique H _ m (((window H).numeral k t).mp g)
  have w : Mem (part V) t (NatPlus.wObj H) := by
    change Mem V t.val H.omega
    rw [← e]
    exact (H.numbers _).mp h
  exact covered_pair (covered_num (s _ H.omega_head.1)) (covered_pair (covered_num w) c r) l

theorem climb {d f : Old V} (g : Parse.Good (part V) d f)
    (four : ∀ x : Old V, Mem (part V) x d → Parse.Descent.Path V 4 f.val x.val → Covered H x)
    (six : ∀ x : Old V, Mem (part V) x d → Parse.Descent.Path V 6 f.val x.val → Covered H x) :
    Covered H f := by
  obtain ⟨n,p,l,b⟩ := g
  rcases b with ⟨k,e⟩|⟨k,m,_⟩|⟨k,i,j,q,⟨mi,_⟩,mj,_⟩|⟨k,_,_,m,_⟩
  · obtain ⟨i,j,q,mi,mj⟩ := e
    have num := l _ H.omega_head.1
    have low (z : Old V) (h : Mem (part V) z n) : Covered H z :=
      covered_num (show Mem (part V) z (NatPlus.wObj H) from omega_sub H _ num _ h)
    have c := covered_pair (low i mi) (low j mj) q
    exact k.elim (fun h => covered_node h l c) (fun h => covered_node h l c)
  · have w := ((window H).node _ _ _ _).mp k
    exact covered_node k l (four _ m (w.down (i := 0) rfl))
  · have w := ((window H).node _ _ _ _).mp k
    have e := (Image.pair_part H _ _ _).mp q
    have a := six _ mi (w.down (i := 2) (Parse.Descent.below (k := 0) e (.inl rfl) rfl))
    have b := six _ mj (w.down (i := 2) (Parse.Descent.below (k := 0) e (.inr rfl) rfl))
    exact covered_node k l (covered_pair a b q)
  · have w := ((window H).node _ _ _ _).mp k
    exact covered_node k l (four _ m (w.down (i := 0) rfl))

theorem covered_formula {f n : Old V} (p : Parse.Well (part V) f n) :
    Covered H f := by
  obtain ⟨_,d,l,g⟩ := p
  have obs : Term {BoundedDef.old} (BoundedDef.old (V := V)) := .inl rfl
  have bad : Def V {BoundedDef.old}
      (fun x : Old V => Mem (part V) x d ∧ ¬Covered H x) :=
    (Def.mem obs (Term.const d.val)).and
      (covered_def H (z := id) obs).neg
  obtain ⟨b,h,s⟩ := bad.separate H H.carrier fun x => (H.old _).mp x.property
  by_contra n
  apply Parse.Descent.no_descent H b ⟨f.val,(s _).mpr ⟨l,n⟩⟩
  intro u t
  let z : Old V := ⟨u,(H.old _).mpr (h _ t)⟩
  obtain ⟨m,v⟩ := (s z).mp t
  by_contra fail
  apply v
  apply climb (g z m)
  · intro x l r
    exact Classical.byContradiction fun e => fail (.inl ⟨x.val,(s _).mpr ⟨l,e⟩,r⟩)
  · intro x l r
    exact Classical.byContradiction fun e => fail (.inr ⟨x.val,(s _).mpr ⟨l,e⟩,r⟩)

def Prefix (s : Old V) (i : O H) (t : Old V) :=
  Graph.OnDomain (part V) t (obj H i) ∧
    ∀ z, Mem (part V) z t → Mem (part V) z s

theorem on_def (H : HeadData V) {x y : X → Old V}
    (p : Term Γ (fun z => (x z).val)) (q : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => Graph.OnDomain (part V) (x z) (y z)) := by
  let σ := fun n (z : X) => if n = 0 then x z else y z
  have obs (n) : Term Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact p | exact q
  exact (Def.head H (Pure.on_matrix 0 1) σ obs).congr fun _ => Graph.onDomain_real 0 1

theorem prefix_def {i : X → O H} {s t : X → Old V}
    (l : Term Γ (fun z => (s z).val)) (a : Term Γ (fun z => mark (i z)))
    (b : Term Γ (fun z => (t z).val)) :
    Def V Γ (fun z => Prefix (s z) (i z) (t z)) := by
  refine (on_def H (y := obj H ∘ i) b a).and ?_
  refine allOld H ?_
  intro Y Δ π m x h
  exact (mem_old_def h (m.term b)).imp (mem_old_def h (m.term l))

theorem prefix_same {i : O H} (p : Prefix s i t)
    (f : Graph.OnDomain (part V) s (obj H i)) : t = s := by
  apply Image.ext H.model
  intro z
  refine ⟨p.2 z,fun m => ?_⟩
  obtain ⟨i,y,b,e⟩ := f.1 z m
  obtain ⟨u,⟨a,l,h⟩,_⟩ := p.1.2 i b
  obtain rfl := f.single (x := i) (y := y) (z := u) ⟨z,m,e⟩ ⟨a,p.2 a l,h⟩
  exact (Image.pair_unique H.model e h).symm ▸ l

theorem prefix_base (H : HeadData V) (s : Old V) :
    ∃ t, Covered H t ∧ Prefix s (zero H) t := by
  refine ⟨_,covered_ord (zero H),⟨?_,?_⟩,?_⟩
  · intro z l; exact (empty H z l).elim
  · intro z l; exact (empty H z l).elim
  intro z l; exact (empty H z l).elim

theorem prefix_step {i n : O H} (g : Graph.OnDomain (part V) s (obj H n))
    (values : ∀ a x, Graph.Entry (part V) s a x → Covered H x)
    (l : i < n) (c : Covered H t) (p : Prefix s i t) :
    ∃ v, Covered H v ∧ Prefix s (next H i) v := by
  obtain ⟨x,⟨z,m,r⟩,_⟩ := g.2 (obj H i) l
  have e : Graph.Entry (part V) s (obj H i) x := ⟨z,m,r⟩
  have b := covered_pair (covered_ord i) (values _ _ e) r
  obtain ⟨d,h⟩ := Image.double H.model z z
  obtain ⟨v,k⟩ := PairLex.combine H.model t d
  have add : Add (part V) t z v := fun y =>
    (k y).trans (or_congr Iff.rfl ((h y).trans or_self_iff))
  have sub (y) (u : Mem (part V) y v) : Mem (part V) y s :=
    ((add _).mp u).elim (p.2 y) (fun w => w.symm ▸ m)
  refine ⟨_,covered_add c b add,⟨?_,?_⟩,sub⟩
  · intro w u
    rcases (add _).mp u with d|rfl
    · obtain ⟨j,y,a,q⟩ := p.1.1 _ d
      exact ⟨j,y,(succ H _ _).mpr (.inl a),q⟩
    exact ⟨_,_,(succ H _ _).mpr (.inr rfl),r⟩
  intro j a
  have hit : ∃ y, Graph.Entry (part V) v j y := by
    rcases (succ H _ _).mp a with k|rfl
    · obtain ⟨y,⟨w,u,h⟩,_⟩ := p.1.2 _ k
      exact ⟨y,w,(add _).mpr (.inl u),h⟩
    exact ⟨x,z,(add _).mpr (.inr rfl),r⟩
  have lift {y} (e : Graph.Entry (part V) v j y) : Graph.Entry (part V) s j y := by
    obtain ⟨w,u,q⟩ := e
    exact ⟨w,sub w u,q⟩
  obtain ⟨y,q⟩ := hit
  exact ⟨y,q,fun _ r => g.single (lift r) (lift q)⟩

theorem covered_tuple {n : Old V} (fin : Val.Finite (part V) n)
    (g : Graph.OnDomain (part V) s n)
    (values : ∀ a x, Graph.Entry (part V) s a x → Covered H x) :
    Covered H s := by
  have hn := fin _ H.omega_head.1
  let m := asOrd H n (PairLex.member_ord (ord H (omega H)) hn)
  let bad (i : O H) := i ≤ m ∧ ¬ ∃ t, Covered H t ∧ Prefix s i t
  have d : Def V {mark} bad := by
    have l : Term {mark} (mark (H := H)) := .inl rfl
    refine (le_mark (x := id) (y := fun _ => m) l (Term.const _)).and (Def.neg ?_)
    refine exOld H ?_
    intro Y Δ π a t r
    exact (covered_def H r).and (prefix_def (s := fun _ => s) (i := π)
      (Term.const _) (a.term l) r)
  by_contra e
  have no : bad m := by
    refine ⟨le_rfl,?_⟩
    rintro ⟨t,c,p⟩
    exact e (prefix_same p g ▸ c)
  obtain ⟨i,⟨l,f⟩,w⟩ := least_ord d ⟨m,no⟩
  have lo : i < omega H := l.trans_lt (show m < omega H from hn)
  rcases Val.Bounded.decompose H (n := mark i) lo with q|⟨j,hj,p⟩
  · have r : i = zero H := obj_inj H (Image.ext H.model fun t =>
      iff_of_false (q t.val) (empty H t))
    exact f (r.symm ▸ prefix_base H s)
  let z : Old V := ⟨j,H.closed (obj H i).property hj⟩
  obtain ⟨u,t,k⟩ := (old_mem H z i).mp hj
  have eq : next H u = i := by
    apply obj_inj H
    apply Image.ext H.model
    intro y
    rw [succ,k]
    exact (or_congr Iff.rfl Subtype.val_inj.symm).trans (p y.val).symm
  obtain ⟨b,c,h⟩ : ∃ t, Covered H t ∧ Prefix s u t :=
    Classical.byContradiction fun b => w _ t ⟨t.le.trans l,b⟩
  have a := prefix_step (n := m) g values (t.trans_le l) c h
  rw [eq] at a
  exact f a

#print axioms covered_formula
#print axioms covered_tuple

theorem all_covered (H : HeadData V) (vl : Constructible Truth.checks (part V)) :
    ∀ z : Old V, Covered H z := by
  let bad (i : O H) := ∃ a d t z : Old V, Run H i a d t ∧ Mem (part V) z a ∧ ¬ Covered H z
  have defn : Def V {mark} bad := by
    have l : Term {mark} (mark (H := H)) := .inl rfl
    refine exOld H ?_
    intro Y Δ π m a b
    refine exOld H ?_
    intro Z Θ ρ n d f
    refine exOld H ?_
    intro S Λ τ r t g
    refine exOld H ?_
    intro W Ω v w z s
    let u := r.trans w
    let k := n.trans u
    exact (run_def (i := π ∘ ρ ∘ τ ∘ v) ((m.trans k).term l) (k.term b) (u.term f)
      (w.term g)).and ((mem_old_def s (k.term b)).and (covered_def H s).neg)
  intro z
  by_contra no
  obtain ⟨c,g,b,h,mz⟩ := vl z
  rw [Truth.local_exact] at h
  obtain ⟨d,t,row⟩ := h.2.2.2.2
  obtain ⟨i,⟨a,d,t,z,⟨c,g,b,h,row⟩,m,fail⟩,least⟩ := least_ord defn
    ⟨asOrd H c h.1,b,d,t,z,⟨c,g,b,h,row⟩,mz,no⟩
  obtain ⟨through,_,_,vac,lim,succ'⟩ := h.2.2.2.1 _ _ _ _ row
  by_cases e : Levels.Vacant (part V) (obj H i)
  · exact vac e z m
  by_cases p : ∃ j, Levels.Before (part V) j (obj H i)
  · obtain ⟨j,before⟩ := p
    obtain ⟨u,l,rfl⟩ := (old_mem H j i).mp before.1
    obtain ⟨a₀,d₀,t₀,row₀⟩ := h.2.2.1 _ (.inl (through.down h.1 before.1))
    obtain ⟨f,p,legal,name⟩ := (succ' _ before _ _ _ row₀).1 z m
    obtain ⟨_,_,_,_,well⟩ := legal.2
    have cf := covered_formula (H := H) well
    have valid : Truth.RowTest (part V) a₀ d₀ t₀ := (h.2.2.2.1 _ _ _ _ row₀).2.2.1
    obtain ⟨n,num,len,rng⟩ := (valid.1.1 p).mp legal.1
    have cp : Covered H p := covered_tuple num len (fun j y r =>
      Classical.byContradiction fun no => least _ l ⟨a₀,d₀,t₀,y,⟨c,g,b,h,row₀⟩,rng _ _ r,no⟩)
    exact fail (covered_by cf cp (u := u) ⟨a₀,d₀,t₀,⟨c,g,b,h,row₀⟩,name⟩)
  obtain ⟨j,v,a₀,d₀,t₀,row₀,m₀⟩ := (lim ⟨e,p⟩ z).mp m
  obtain ⟨u,l,rfl⟩ := (old_mem H j i).mp v
  exact least _ l ⟨a₀,d₀,t₀,z,⟨c,g,b,h,row₀⟩,m₀,fail⟩

#print axioms all_covered


end OmegaY.PTO.Gap.Thin.HullCatalog
