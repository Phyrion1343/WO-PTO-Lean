import OneYTruth.Gap.SetTreeLGraph

/-!
# Internal collapse of relations in the constructible class

The outputs of partial solutions form a transitive class with a
single-valued indexing by the given domain. Its set bound in the
ambient universe gives a constructible bound by reflection. Separation
then forms the simultaneous solution in the constructible class.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {x y z r i j b w : Obj A}

theorem coords {q : Obj A} (h : L q) (p : Graph.Entry (V A) q x y) : L x ∧ L y := by
  have m := h.down (entry_iff.mp p)
  have n := m.down ((mem_double _ _ _).mpr (.inr rfl))
  exact ⟨n.down ((mem_double _ _ _).mpr (.inl rfl)),n.down ((mem_double _ _ _).mpr (.inr rfl))⟩

theorem collect {P : Obj A → Obj A → Prop} (p : Binary P) (a : L x)
    (inL : ∀ i y, mem i x → P i y → L y)
    (one : ∀ ⦃i y z⦄, mem i x → P i y → P i z → y = z)
    (down : ∀ ⦃i y z⦄, mem i x → P i y → mem z y → ∃ j, mem j x ∧ P j z) :
    ∃ t, L t ∧ ∀ y, mem y t ↔ ∃ i, mem i x ∧ P i y := by
  let S : Indexing x := ⟨fun i y => L i ∧ L y ∧ P i y,p.pull,fun {_ _ _} h l k => one h l.2.2 k.2.2,by
    intro i y z h k m
    obtain ⟨j,u,v⟩ := down h k.2.2 m
    exact ⟨j,u,a.down u,inL _ _ u v,v⟩⟩
  obtain ⟨b,e⟩ := S.collect
  have r (z) : mem z b ↔ ∃ i, mem i x ∧ P i z := by
    refine (e z).trans (exists_congr fun i => and_congr_right fun h => ?_)
    exact ⟨fun m => m.2.2,fun m => ⟨a.down h,inL _ _ h m,m⟩⟩
  obtain ⟨_,_,_,_,s,k⟩ := bound_L (a := b) (by
    intro z l
    obtain ⟨i,m,n⟩ := (r _).mp l
    exact inL _ _ m n)
  have d : Unary (fun y => ∃ i, mem i x ∧ P i y) :=
    fun h => exMem (Term.const a) fun _ m _ t => p t (h.comp m)
  obtain ⟨t,o,v⟩ := d.separate s.inside
  exact ⟨t,o,fun z => (v _).trans (and_iff_right_of_imp fun m => k _ ((r _).mpr m))⟩

namespace Collapse

def Local (x r f : Obj A) :=
  ∀ i, mem i x → ∀ y, L y → Graph.Entry (V A) f i y →
    (∀ j, mem j x → Graph.Entry (V A) r j i → ∃ u, L u ∧ Graph.Entry (V A) f j u) ∧
    ∀ u, mem u y ↔ ∃ j, mem j x ∧ Graph.Entry (V A) r j i ∧ Graph.Entry (V A) f j u

def Rank (x r i y : Obj A) :=
  mem i x ∧ L y ∧ ∃ f, L f ∧ Local x r f ∧ Graph.Entry (V A) f i y

theorem local_def (a : L x) (b : L r) : Unary (Local x r) := by
  intro X Γ f h
  refine allMem (Term.const a) ?_
  intro Y Δ π m i d
  refine allL ?_
  intro Z Θ ρ n y t
  let e := h.comp (m.trans n)
  let k := d.comp n
  refine (Def.entry e k t).imp (Def.and (allMem (Term.const a) ?_) (Def.ext t ?_ ?_))
  · intro U Ξ σ l j p
    refine (Def.entry (Term.const b) p (k.comp l)).imp (exL ?_)
    intro T Λ τ v z u
    exact Def.entry (e.comp (l.trans v)) (p.comp v) u
  · rintro z u ⟨_,_,_,w⟩
    exact (coords (e.inside z) w).2
  intro U Ξ σ l u p
  refine exMem (Term.const a) ?_
  intro T Λ τ v j w
  exact (Def.entry (Term.const b) w (k.comp (l.trans v))).and
    (Def.entry (e.comp (l.trans v)) w (p.comp v))

theorem rank_def (a : L x) (b : L r) : Binary (Rank x r) := by
  intro X Γ i y h k
  refine (Def.mem h (Term.const a)).and ?_
  refine Def.congr (exL (P := fun z f => Local x r f ∧ Graph.Entry (V A) f (i z) (y z)) ?_)
    (fun z => (and_iff_right (k.inside z)).symm)
  intro Y Δ π m f t
  exact (local_def a b t).and (Def.entry t (h.comp m) (k.comp m))

theorem rank_outer (a : L x) (b : L r) : Relation (Rank x r) := by
  intro X Γ i y h k
  refine (Binary.pull (R := Rank x r) (rank_def a b) h k).congr fun z => ?_
  exact ⟨fun m => m.2.2,fun m => ⟨a.down m.1,m.2.1,m⟩⟩

theorem Rank.down (m : Rank x r i y) (k : mem z y) :
    ∃ j, mem j x ∧ Graph.Entry (V A) r j i ∧ Rank x r j z := by
  obtain ⟨p,q,f,l,s,e⟩ := m
  obtain ⟨j,t,u,v⟩ := ((s _ p _ q e).2 _).mp k
  exact ⟨_,t,u,t,q.down k,f,l,s,v⟩

theorem Rank.back (m : Rank x r i y) (k : mem j x) (l : Graph.Entry (V A) r j i) :
    ∃ z, mem z y ∧ Rank x r j z := by
  obtain ⟨p,q,f,t,s,e⟩ := m
  obtain ⟨z,h,o⟩ := (s _ p _ q e).1 _ k l
  exact ⟨z,((s _ p _ q e).2 _).mpr ⟨_,k,l,o⟩,k,h,f,t,s,o⟩

theorem unique (a : L x) (b : L r) (m : Rank x r i y) (n : Rank x r i z) : y = z := by
  let P (y) := ∀ i z, Rank x r i y → Rank x r i z → y = z
  have d : Property P := by
    intro X Γ y h
    refine allObj ?_
    intro Y Δ π l i u
    refine allObj ?_
    intro Z Θ ρ k z t
    let j := u.expr.comp k
    let e := h.comp (l.trans k)
    exact (rank_outer a b j e).imp ((rank_outer a b j t.expr).imp (e.eq t.expr))
  refine Property.induct (P := P) d ?_ y i z m n
  intro y prev i z m n
  apply ext
  intro u
  constructor
  · intro p
    obtain ⟨j,t,k,v⟩ := m.down p
    obtain ⟨w,l,q⟩ := n.back t k
    exact (prev _ p _ _ v q).symm ▸ l
  intro p
  obtain ⟨j,t,k,v⟩ := n.down p
  obtain ⟨w,l,q⟩ := m.back t k
  exact prev _ l _ _ q v ▸ l

theorem full (a : L x) (b : L r) :
    ∃ f t, L f ∧ L t ∧ Local x r f ∧ Graph.Onto (V A) f t ∧ Graph.Clean (V A) f x ∧
      ∀ i y, Graph.Entry (V A) f i y ↔ Rank x r i y := by
  obtain ⟨t,h,v⟩ := collect (rank_def a b) a (fun _ _ _ m => m.2.1)
    (fun {_ _ _} _ m n => unique a b m n) (by
      intro i y z _ m p
      obtain ⟨j,k,_,e⟩ := m.down p
      exact ⟨_,k,e⟩)
  obtain ⟨f,l,w,e⟩ := relation (rank_def a b) a h
    (fun i y p => ⟨p.1,(v _).mpr ⟨i,p.1,p⟩⟩)
  refine ⟨_,_,l,h,?_,?_,?_,e⟩
  rotate_right
  · intro z m
    obtain ⟨i,y,k,rfl⟩ := (w _).mp m
    exact ⟨i,y,k.1,pair_iff.mpr rfl⟩
  · intro i _ y _ k
    have m := (e _ _).mp k
    constructor
    · intro j p q
      obtain ⟨u,_,s⟩ := m.back p q
      exact ⟨u,s.2.1,(e _ _).mpr s⟩
    intro u
    constructor
    · intro w
      obtain ⟨j,k,l,z⟩ := m.down w
      exact ⟨_,k,l,(e _ _).mpr z⟩
    rintro ⟨j,k,p,q⟩
    obtain ⟨v,d,s⟩ := m.back k p
    exact unique a b s ((e _ _).mp q) ▸ d
  intro y
  change mem y t ↔ _
  rw [v]
  exact exists_congr fun i => ⟨fun h => (e _ _).mpr h.2,fun h =>
    ⟨((e _ _).mp h).1,(e _ _).mp h⟩⟩

def Minimal (x r : Obj A) :=
  ∀ b, L b → (∀ i, mem i b → mem i x) → (∃ i, mem i b) →
    ∃ i, mem i b ∧ ∀ j, mem j b → ¬Graph.Entry (V A) r j i

theorem total (a : L x) (b : L r) (m : Minimal x r) :
    ∀ i, mem i x → ∃ y, Rank x r i y := by
  obtain ⟨f,t,l,h,s,v,_,e⟩ := full a b
  have d : Unary (fun i => ¬∃ y, L y ∧ Graph.Entry (V A) f i y) := by
    intro X Γ i u
    refine Def.neg (exL ?_)
    intro Y Δ π w j q
    exact Def.entry (Term.const l) (u.comp w) q
  obtain ⟨c,g,k⟩ := d.separate a
  intro i u
  by_contra n
  obtain ⟨j,z,least⟩ := m c g (fun _ p => ((k _).mp p).1)
    ⟨i,(k _).mpr ⟨u,fun ⟨y,_,p⟩ => n ⟨y,(e _ _).mp p⟩⟩⟩
  obtain ⟨q,o⟩ := (k _).mp z
  have ready (u) (w : mem u x) (p : Graph.Entry (V A) r u j) :
      ∃ y, L y ∧ Graph.Entry (V A) f u y :=
    Classical.byContradiction fun n => least _ ((k _).mpr ⟨w,n⟩) p
  let P (y : Obj A) := ∃ u, mem u x ∧ Graph.Entry (V A) r u j ∧ Graph.Entry (V A) f u y
  have d : Unary P := by
    intro X Γ y p
    refine exMem (Term.const a) ?_
    intro Y Δ π w u d
    exact (Def.entry (Term.const b) d (Term.const (a.down q))).and
      (Def.entry (Term.const l) d (p.comp w))
  obtain ⟨y,c,eq⟩ := d.separate h
  have output (u) : mem u y ↔ P u := (eq _).trans (and_iff_right_of_imp
    (fun ⟨i,_,_,p⟩ => (v _).mpr ⟨i,p⟩))
  obtain ⟨g,o'⟩ := adjoin f (pair j y)
  have lg := l.add ((a.down q).pair c) o'
  have add := adjoin_entry o'
  have past (u w) (p : mem u x) (e : L w) (m : Graph.Entry (V A) f u w) (k z)
      (d : mem k x) (r' : Graph.Entry (V A) r k u) :
      Graph.Entry (V A) g k z ↔ Graph.Entry (V A) f k z := by
    obtain ⟨z',lz,t⟩ := (s _ p _ e m).1 _ d r'
    exact (add _ _).trans (or_iff_left (fun ⟨a,_⟩ => o ⟨z',lz,a ▸ t⟩))
  have loc : Local x r g := by
    intro k d u w entry
    rcases (add _ _).mp entry with p|⟨rfl,rfl⟩
    · have l := s _ d _ w p
      exact ⟨fun i a b => by
        obtain ⟨z,k,t⟩ := l.1 _ a b
        exact ⟨_,k,(add _ _).mpr (.inl t)⟩,fun z => (l.2 _).trans
          (exists_congr fun i => and_congr_right fun a => and_congr_right fun b =>
             (past _ _ d w p _ _ a b).symm)⟩
    refine ⟨fun i a b => ?_,fun z => (output _).trans
      (exists_congr fun i => and_congr_right fun a => and_congr_right fun b => ?_)⟩
    · obtain ⟨z,k,t⟩ := ready _ a b
      exact ⟨_,k,(add _ _).mpr (.inl t)⟩
    obtain ⟨z',lz,t⟩ := ready _ a b
    exact ((add _ _).trans (or_iff_left (fun ⟨a,_⟩ => o ⟨z',lz,a ▸ t⟩))).symm
  exact o ⟨y,c,(e _ _).mpr ⟨q,c,g,lg,loc,(add _ _).mpr (.inr ⟨rfl,rfl⟩)⟩⟩

theorem collapse (a : L x) (b : L r) (m : Minimal x r) :
    ∃ f t, L f ∧ L t ∧ Graph.OnDomain (V A) f x ∧ Graph.Onto (V A) f t ∧
      ∀ i y, Graph.Entry (V A) f i y → ∀ u, mem u y ↔
        ∃ j, mem j x ∧ Graph.Entry (V A) r j i ∧ Graph.Entry (V A) f j u := by
  obtain ⟨f,t,l,h,s,v,c,e⟩ := full a b
  refine ⟨_,_,l,h,⟨c,?_⟩,v,?_⟩
  · intro i u
    obtain ⟨y,p⟩ := total a b m _ u
    exact ⟨_,(e _ _).mpr p,fun z k => unique a b ((e _ _).mp k) p⟩
  intro i y w
  have p := (e _ _).mp w
  exact (s _ p.1 _ p.2.1 w).2

#print axioms collapse
end Collapse

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
