import OneYTruth.Gap.SetTreeLCollapse

/-!
# Absoluteness of triangular ordinal labels for the constructible class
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


variable {i j x y z u v : Obj A}

theorem pairArg {R : X → Obj A → Prop} (a : Term Γ f) (b : Term Γ g)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => R (π z) (y z))) :
    Def Γ (fun x => R x (pair (f x) (g x))) := by
  refine (exL (P := fun x y => y = pair (f x) (g x) ∧ R x y)
    (fun π m y t => (Def.pair t (a.comp m) (b.comp m)).and (d π m y t))).congr fun x => ?_
  exact ⟨fun ⟨_,_,e,p⟩ => e ▸ p,fun p => ⟨_,(a.inside _).pair (b.inside _),rfl,p⟩⟩

theorem allEntry {R : X → Obj A → Obj A → Prop} (a : Term Γ f)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ i y : Y → Obj A, Term Δ i → Term Δ y → Def Δ (fun z => R (π z) (i z) (y z))) :
    Def Γ (fun x => ∀ i y, Graph.Entry (V A) (f x) i y → R x i y) := by
  have h : Def Γ (fun x => ∀ i, L i → ∀ y, L y → Graph.Entry (V A) (f x) i y → R x i y) := by
    refine allL ?_
    intro Y Δ π m i t
    refine allL ?_
    intro Z Θ ρ n y u
    exact (Def.entry (a.comp (m.trans n)) (t.comp n) u).imp (d _ (m.trans n) _ _ (t.comp n) u)
  exact h.congr fun _ => ⟨fun p i y k => p _ (coords (a.inside _) k).1 _
    (coords (a.inside _) k).2 k,fun p i _ y _ => p i y⟩

theorem unpair (e : L (pair x y)) : L x ∧ L y := by
  have n := e.down ((mem_double _ _ _).mpr (.inr rfl))
  exact ⟨n.down ((mem_double _ _ _).mpr (.inl rfl)),n.down ((mem_double _ _ _).mpr (.inr rfl))⟩

theorem Def.entryPair {p : X → Obj A} (s : Term Γ p) (e : Term Γ f) (u : Term Γ g)
    (v : Term Γ k) : Def Γ (fun t => Graph.Entry (V A) (p t) (SetTree.pair (f t) (g t)) (k t)) :=
  pairArg (R := fun t q => Graph.Entry (V A) (p t) q (k t)) e u (fun _ m _ w => Def.entry (s.comp m) w (v.comp m))

theorem Def.someEntry (s : Term Γ f) (e : Term Γ g) :
    Def Γ (fun t => ∃ u, Graph.Entry (V A) (f t) (g t) u) := by
  refine (exL (P := fun t u => Graph.Entry (V A) (f t) (g t) u)
    (fun _ m _ h => Def.entry (s.comp m) (e.comp m) h)).congr fun t => ?_
  exact exists_congr fun _ => and_iff_right_of_imp fun h => (coords (s.inside _) h).2

open Triangle

theorem cell_def (e : Term Γ f) (u : Term Γ g) : Def Γ (fun x => Cell (f x) (g x)) :=
  (Def.ordinal e).and ((Def.mem u e).or (Def.eq u e))

theorem lt_def (e : Term Γ f) (u : Term Γ g) (v : Term Γ k) (w : Term Γ l) :
    Def Γ (fun x => Lt (f x) (g x) (k x) (l x)) :=
  (Def.mem e v).or ((Def.eq e v).and (Def.mem u w))

theorem allCell {R : X → Obj A → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ i y : Y → Obj A, Term Δ i → Term Δ y → Def Δ (fun z => R (π z) (i z) (y z))) :
    Def Γ (fun x => ∀ i j, Cell i j → R x i j) := by
  have h : Def Γ (fun x => ∀ i, L i → ∀ j, L j → Cell i j → R x i j) := by
    refine allL ?_
    intro Y Δ π m i t
    refine allL ?_
    intro Z Θ ρ n j u
    exact (cell_def (t.comp n) u).imp (d _ (m.trans n) _ _ (t.comp n) u)
  exact h.congr fun _ => ⟨fun p i j k => p _ (ord_L k.1) _ (ord_L k.right) k,
    fun p i _ j _ => p i j⟩

theorem exCell {R : X → Obj A → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ i y : Y → Obj A, Term Δ i → Term Δ y → Def Δ (fun z => R (π z) (i z) (y z))) :
    Def Γ (fun x => ∃ i j, Cell i j ∧ R x i j) := by
  refine (allCell (R := fun x i j => ¬R x i j)
    (fun π m i j h k => (d π m i j h k).neg)).neg.congr fun x => ?_
  simp

theorem local_def : Unary (@Local _ W D A) := by
  intro X Γ g s
  refine allCell ?_
  intro Y Δ π m i j a b
  let P (y : Y) (z : Obj A) :=
    (∀ w, mem w z ↔ ∃ u v, Cell u v ∧ Lt u v (i y) (j y) ∧
      Graph.Entry (V A) (g (π y)) (pair u v) w) ∧
    ∀ u v, Cell u v → Lt u v (i y) (j y) → ∃ w, Graph.Entry (V A) (g (π y)) (pair u v) w
  have t : Def Δ (fun y => ∀ z, L z → Graph.Entry (V A) (g (π y)) (pair (i y) (j y)) z →
      P y z) := by
    refine allL ?_
    intro Z Θ ρ n z e
    let r := s.comp (m.trans n)
    let α := a.comp n
    let β := b.comp n
    refine (Def.entryPair r α β e).imp (Def.and (Def.ext e ?_ (by
      intro U Ξ σ l w d
      refine exCell ?_
      intro T Φ τ k u v h t
      exact (lt_def h t (α.comp (l.trans k)) (β.comp (l.trans k))).and
        (Def.entryPair (r.comp (l.trans k)) h t (d.comp k)))) (allCell ?_))
    · rintro y _ ⟨_,_,_,_,p⟩
      exact (coords (r.inside y) p).2
    intro U Ξ σ l u v h t
    refine (lt_def h t (α.comp l) (β.comp l)).imp ?_
    refine pairArg (R := fun x p => ∃ w, Graph.Entry (V A) (g (π (ρ (σ x)))) p w) h t ?_
    intro T Φ τ k p d
    exact Def.someEntry (r.comp (l.trans k)) d
  exact t.congr fun _ => ⟨fun p z h => p _ (coords (s.inside _) h).2 h,fun p z _ => p z⟩

theorem pre_def : Binary (@Pre _ W D A) := by
  intro X Γ p q a b
  have t : Def Γ (fun z => ∃ i, L i ∧ ∃ j, L j ∧ ∃ x, L x ∧ ∃ y, L y ∧
      p z = pair i j ∧ q z = pair x y ∧ Lt i j x y) := by
    refine exL ?_
    intro Y Δ π m i h
    refine exL ?_
    intro Z Θ ρ n j k
    refine exL ?_
    intro T Λ τ u x e
    refine exL ?_
    intro U Ξ χ r y f
    let l := u.trans r
    let s := n.trans l
    let t := m.trans s
    let α := h.comp s
    let β := k.comp l
    let δ := e.comp r
    exact (Def.pair (a.comp t) α β).and ((Def.pair (b.comp t) δ f).and (lt_def α β δ f))
  refine t.congr fun z => ⟨fun ⟨i,_,j,_,x,_,y,_,l⟩ => ⟨i,j,x,y,l⟩,?_⟩
  rintro ⟨i,j,x,y,h,k,w⟩
  obtain ⟨l,n⟩ := unpair (h ▸ a.inside z)
  obtain ⟨r,s⟩ := unpair (k ▸ b.inside z)
  exact ⟨_,l,_,n,_,r,_,s,h,k,w⟩


theorem predecessors (p : Cell x y) : ∃ a, L a ∧ ∀ z, mem z a ↔
    ∃ i j, Cell i j ∧ (Lt i j x y ∨ i = x ∧ j = y) ∧ z = pair i j := by
  obtain ⟨b,h,n⟩ := ordinal_next p.1
  let P (i j : Obj A) := Cell i j ∧ (Lt i j x y ∨ i = x ∧ j = y)
  have d : Binary P := by
    intro X Γ i j k l
    exact (cell_def k l).and ((lt_def k l (Term.const (ord_L p.1)) (Term.const (ord_L p.right))).or
      ((Def.eq k (Term.const (ord_L p.1))).and (Def.eq l (Term.const (ord_L p.right)))))
  have e (i j) (u : P i j) : mem i b ∧ mem j b := by
    have m : mem i b := by
      rw [before_mem n h]
      rcases u.2 with (t|⟨rfl,_⟩)|⟨rfl,_⟩
      · exact .inl t
      · exact .inr rfl
      exact .inr rfl
    exact ⟨m,u.1.2.elim (h.1 _ m _) fun r => r.symm ▸ m⟩
  obtain ⟨a,w,r,_⟩ := Relative.relation d (ord_L h) (ord_L h) e
  refine ⟨_,w,fun z => (r z).trans ?_⟩
  simp only [P,and_assoc]

theorem rank (p : Cell x y) : ∃ z g, L g ∧ Local g ∧ Graph.Entry (V A) g (pair x y) z := by
  obtain ⟨a,la,s⟩ := predecessors p
  let P (i j : Obj A) := mem i a ∧ mem j a ∧ Pre i j
  have d : Binary P := by
    intro X Γ i j k l
    exact (Def.mem k (Term.const la)).and ((Def.mem l (Term.const la)).and (pre_def k l))
  obtain ⟨r,lr,_,t⟩ := Relative.relation d la la (fun _ _ h => ⟨h.1,h.2.1⟩)
  have m : SetRank.Min (V A) a r := by
    intro b sub h
    obtain ⟨w,u⟩ := h
    obtain ⟨i,j,c,_,rfl⟩ := (s _).mp (sub _ u)
    have k : Relation (fun i j => mem (pair i j) b) := by
      intro X Γ i j f g
      exact (f.pair g).mem (Expr.const _ _)
    obtain ⟨i,j,_,q,l⟩ := least_cell (P := fun i j => mem (pair i j) b) k ⟨_,_,c,u⟩
    refine ⟨_,q,?_⟩
    intro z n e
    obtain ⟨u,v,a',_,rfl⟩ := (s _).mp (sub _ n)
    exact l _ _ a' (pre_iff.mp ((t _ _).mp e).2.2) n
  obtain ⟨g,_,lg,_,h,_,l⟩ := Collapse.collapse la lr (fun b _ => m b)
  obtain ⟨z,q,_⟩ := h.2 _ ((s _).mpr ⟨_,_,p,.inr ⟨rfl,rfl⟩,rfl⟩)
  refine ⟨_,g,lg,?_,q⟩
  intro i j _ z k
  constructor
  swap
  · intro a b c f
    obtain ⟨_,_,o,v,w⟩ := (s _).mp (h.domain k)
    obtain ⟨rfl,rfl⟩ := pair_split w
    have lt : Lt a b x y := by
      rcases v with l|⟨rfl,rfl⟩
      · exact f.trans l p
      exact f
    obtain ⟨u,v,_⟩ := h.2 _ ((s _).mpr ⟨_,_,c,.inl lt,rfl⟩)
    exact ⟨u,v⟩
  intro u
  rw [l _ _ k]
  constructor
  · rintro ⟨v,n,e,f⟩
    obtain ⟨x,y,a',_,rfl⟩ := (s _).mp n
    exact ⟨_,_,a',pre_iff.mp ((t _ _).mp e).2.2,f⟩
  rintro ⟨x,y,_,n,f⟩
  exact ⟨_,h.domain f,(t _ _).mpr ⟨h.domain f,h.domain k,pre_iff.mpr n⟩,f⟩


theorem rank_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => Rank (f t) (g t) (k t)) := by
  have d : Def Γ (fun t => ∃ u, L u ∧ Local u ∧
      Graph.Entry (V A) u (pair (f t) (g t)) (k t)) := by
    refine exL ?_
    intro Y Δ π m u v
    exact (local_def v).and (Def.entryPair v (a.comp m) (b.comp m) (c.comp m))
  refine ((cell_def a b).and d).congr fun t => ⟨fun ⟨h,_,_,p⟩ => ⟨h,_,p⟩,?_⟩
  intro p
  obtain ⟨z,u,l,m,v⟩ := Relative.rank p.1
  obtain rfl := Triangle.unique (b := z) p ⟨p.1,u,m,v⟩
  exact ⟨p.1,_,l,m,v⟩


theorem bit_def (b : L x) (a : Term Γ f) (c : Term Γ k) :
    Def Γ (fun t => Bit x (f t) (k t)) := by
  refine (Def.ordinal a).and ?_
  have d : Def Γ (fun t => ∃ y, L y ∧ Adjoin (f t) (f t) y ∧ Rank y x (k t)) := by
    refine exL ?_
    intro Y Δ π m y v
    exact (Def.adjoin (a.comp m) (a.comp m) v).and
      (rank_def v (Term.const b) (c.comp m))
  exact d.congr fun _ => exists_congr fun _ => and_iff_right_of_imp fun h => ord_L h.2.1.1

theorem branch_def (d : L x) (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => ∃ r, Rank (f t) (g t) r ∧ Bit x r (k t)) := by
  have s : Def Γ (fun t => ∃ r, L r ∧ Rank (f t) (g t) r ∧ Bit x r (k t)) := by
    refine exL ?_
    intro Y Δ π m r v
    exact (rank_def (a.comp m) (b.comp m) v).and (bit_def d v (c.comp m))
  exact s.congr fun _ => exists_congr fun _ => and_iff_right_of_imp fun h => ord_L h.1.ord

theorem join_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => Join (f t) (g t) (k t)) :=
  (branch_def (num_L _ _) a b c).or (branch_def (num_L _ _) b a c)

#print axioms join_def

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
