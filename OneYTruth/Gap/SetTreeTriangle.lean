import OneYTruth.Gap.SetTreeClass

/-!
# Definable collapse of lexicographic triangles in the countable background

Local collapses need agree only on the cells they both contain.
A triangle is closed downwards in every larger triangle.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Triangle
variable {x y x' y' : Obj A}

def Cell (x y : Obj A) := Ord x ∧ (mem y x ∨ y = x)
def Lt (x y u v : Obj A) := mem x u ∨ x = u ∧ mem y v

theorem Cell.right (h : Cell x y) : Ord y :=
  h.2.elim (member_ord h.1) fun e => e.symm ▸ h.1

theorem cell_def (e : Expr Γ p) (f : Expr Γ q) :
    Def A Γ (fun z => Cell (p z) (q z)) :=
  e.ordinal.and ((f.mem e).or (f.eq e))

theorem lt_def (e : Expr Γ p) (f : Expr Γ q) (g : Expr Γ l) (h : Expr Γ o) :
    Def A Γ (fun z => Lt (p z) (q z) (l z) (o z)) :=
  (e.mem g).or ((e.eq g).and (f.mem h))

theorem Lt.trans (p : Lt i j x y) (q : Lt x y u v) (w : Cell u v) :
    Lt i j u v := by
  rcases p with h|⟨rfl,h⟩ <;> rcases q with t|⟨rfl,t⟩
  · exact .inl (w.1.1 _ t _ h)
  · exact .inl h
  · exact .inl t
  exact .inr ⟨rfl,w.right.1 _ t _ h⟩

theorem total (p : Cell i j) (q : Cell x y) :
    Lt i j x y ∨ (i = x ∧ j = y) ∨ Lt x y i j := by
  rcases compare i x p.1 q.1 with h|rfl|h
  · exact .inl (.inl h)
  · rcases compare j y p.right q.right with h|rfl|h
    · exact .inl (.inr ⟨rfl,h⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr (.inr ⟨rfl,h⟩))
  exact .inr (.inr (.inl h))

theorem least_cell {P : Obj A → Obj A → Prop} (d : Relation P)
    (p : ∃ x y, Cell x y ∧ P x y) :
    ∃ x y, Cell x y ∧ P x y ∧ ∀ i j, Cell i j → Lt i j x y → ¬P i j := by
  let Q (i : Obj A) := ∃ j, Cell i j ∧ P i j
  have e : Property Q := by
    intro X Γ i s
    refine exObj ?_
    intro Y Δ π m j h
    exact (cell_def (s.comp m) h.expr).and (d (s.comp m) h.expr)
  obtain ⟨x,y,a,v⟩ := p
  obtain ⟨i,_,⟨j,t,u⟩,f⟩ := minimal (P := Q) e ⟨_,a.1,_,a,v⟩
  have r : Property (fun j => Cell i j ∧ P i j) := by
    intro X Γ j h
    exact (cell_def (Expr.const _ _) h).and (d (Expr.const _ _) h)
  obtain ⟨z,_,⟨k,l⟩,g⟩ := minimal (P := fun j => Cell i j ∧ P i j) r ⟨_,t.right,t,u⟩
  refine ⟨_,_,k,l,?_⟩
  rintro i' j' m (h|⟨rfl,h⟩) p
  · exact f _ h ⟨_,m,p⟩
  exact g _ h ⟨m,p⟩

def Local (g : Obj A) := ∀ i j, Cell i j → ∀ z, Graph.Entry (V A) g (pair i j) z →
  (∀ w, mem w z ↔ ∃ x y, Cell x y ∧ Lt x y i j ∧ Graph.Entry (V A) g (pair x y) w) ∧
  ∀ x y, Cell x y → Lt x y i j → ∃ w, Graph.Entry (V A) g (pair x y) w

def Rank (x y z : Obj A) := Cell x y ∧ ∃ g, Local g ∧ Graph.Entry (V A) g (pair x y) z

theorem local_def (s : Expr Γ p) : Def A Γ (fun z => Local (p z)) := by
  refine allObj ?_
  intro Y Δ π m i a
  refine allObj ?_
  intro Z Θ ρ n j b
  refine (cell_def (a.expr.comp n) b.expr).imp (allObj ?_)
  intro T Λ τ u z e
  let k := n.trans u
  let t := m.trans k
  refine ((s.comp t).entry ((a.expr.comp k).pair (b.expr.comp u)) e.expr).imp (Def.and (allObj ?_) ?_)
  swap
  · refine allObj ?_
    intro B Ξ α r x f
    refine allObj ?_
    intro R Φ β l y h
    let c := r.trans l
    let γ := f.expr.comp l
    refine (cell_def γ h.expr).imp
      ((lt_def γ h.expr (a.expr.comp (k.trans c)) (b.expr.comp (u.trans c))).imp (exObj ?_))
    intro L Ω σ v w d
    exact (s.comp (t.trans (c.trans v))).entry ((γ.pair h.expr).comp v) d.expr
  intro U Ξ χ r w f
  refine (f.expr.mem (e.expr.comp r)).iff (exObj ?_)
  intro R Φ ψ l x h
  refine exObj ?_
  intro L Ω σ v y g
  let d := l.trans v
  let c := r.trans d
  let α := h.expr.comp v
  let β := g.expr
  exact (cell_def α β).and
    ((lt_def α β (a.expr.comp (k.trans c)) (b.expr.comp (u.trans c))).and
      ((s.comp (t.trans c)).entry (α.pair β) (f.expr.comp d)))

theorem rank_def (e : Expr Γ p) (f : Expr Γ q) (h : Expr Γ l) :
    Def A Γ (fun z => Rank (p z) (q z) (l z)) := by
  refine (cell_def e f).and (exObj ?_)
  intro Y Δ π m g k
  exact (local_def k.expr).and (k.expr.entry ((e.comp m).pair (f.comp m)) (h.comp m))

theorem predecessors (p : Cell x y) : ∃ a, ∀ z, mem z a ↔
    ∃ i j, Cell i j ∧ (Lt i j x y ∨ i = x ∧ j = y) ∧ z = pair i j := by
  obtain ⟨b,h,n⟩ := ordinal_next p.1
  let P (i j : Obj A) := Cell i j ∧ (Lt i j x y ∨ i = x ∧ j = y)
  have d : Relation P := by
    intro X Γ i j k l
    exact (cell_def k l).and ((lt_def k l (Expr.const _ _) (Expr.const _ _)).or
      ((k.eq (Expr.const _ _)).and (l.eq (Expr.const _ _))))
  have e (i j) (u : P i j) : mem i b ∧ mem j b := by
    have m : mem i b := by
      rw [before_mem n h]
      rcases u.2 with (t|⟨rfl,_⟩)|⟨rfl,_⟩
      · exact .inl t
      · exact .inr rfl
      exact .inr rfl
    exact ⟨m,u.1.2.elim (h.1 _ m _) fun r => r.symm ▸ m⟩
  obtain ⟨a,r,_⟩ := relation d e
  refine ⟨_,fun z => (r z).trans ?_⟩
  simp only [P,and_assoc]

def Pre (p q : Obj A) := ∃ i j x y, p = pair i j ∧ q = pair x y ∧ Lt i j x y

theorem pre_def : Relation (@Pre _ W D A) := by
  intro X Γ p q a b
  refine exObj ?_
  intro Y Δ π m i h
  refine exObj ?_
  intro Z Θ ρ n j k
  refine exObj ?_
  intro T Λ τ u x e
  refine exObj ?_
  intro U Ξ χ r y f
  let l := u.trans r
  let s := n.trans l
  let t := m.trans s
  let α := h.expr.comp s
  let β := k.expr.comp l
  let δ := e.expr.comp r
  exact ((a.comp t).eq (α.pair β)).and
    (((b.comp t).eq (δ.pair f.expr)).and (lt_def α β δ f.expr))

theorem pre_iff : Pre (pair i j) (pair x y) ↔ Lt i j x y := by
  refine ⟨?_,fun h => ⟨_,_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨_,_,_,_,p,q,h⟩
  obtain ⟨rfl,rfl⟩ := pair_split p
  obtain ⟨rfl,rfl⟩ := pair_split q
  exact h

theorem rank (p : Cell x y) : ∃ z, Rank x y z := by
  obtain ⟨a,s⟩ := predecessors p
  let P (i j : Obj A) := mem i a ∧ mem j a ∧ Pre i j
  have d : Relation P := by
    intro X Γ i j k l
    exact (k.mem (Expr.const _ _)).and ((l.mem (Expr.const _ _)).and (pre_def k l))
  obtain ⟨r,_,t⟩ := relation (x := a) (y := a) d (fun _ _ h => ⟨h.1,h.2.1⟩)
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
  obtain ⟨g,_,h,_,l⟩ := collapse_graph m
  obtain ⟨z,q,_⟩ := h.2 _ ((s _).mpr ⟨_,_,p,.inr ⟨rfl,rfl⟩,rfl⟩)
  refine ⟨_,p,g,?_,q⟩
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

theorem unique (p : Rank x y a) (q : Rank x y b) : a = b := by
  let P (x y : Obj A) := ∃ a b, Rank x y a ∧ Rank x y b ∧ a ≠ b
  have d : Relation P := by
    intro X Γ x y h k
    refine exObj ?_
    intro Y Δ π m a u
    refine exObj ?_
    intro Z Θ ρ n b l
    let α := h.comp (m.trans n)
    let β := k.comp (m.trans n)
    let γ := u.expr.comp n
    exact (rank_def α β γ).and ((rank_def α β l.expr).and (γ.eq l.expr).neg)
  by_contra ne
  obtain ⟨i,j,c,⟨a,b,⟨_,g,k,l⟩,⟨_,f,s,t⟩,h⟩,r⟩ := least_cell d ⟨_,_,p.1,a,b,p,q,ne⟩
  apply h
  apply ext
  intro z
  rw [(k _ _ c _ l).1,(s _ _ c _ t).1]
  constructor
  · rintro ⟨u,v,w,m,n⟩
    obtain ⟨z',e⟩ := (s _ _ c _ t).2 _ _ w m
    have a : z = z' := Classical.byContradiction fun ne =>
      r _ _ w m ⟨_,_,⟨w,g,k,n⟩,⟨w,f,s,e⟩,ne⟩
    exact ⟨_,_,w,m,a.symm ▸ e⟩
  rintro ⟨u,v,w,m,n⟩
  obtain ⟨z',e⟩ := (k _ _ c _ l).2 _ _ w m
  have a : z = z' := Classical.byContradiction fun ne =>
    r _ _ w m ⟨_,_,⟨w,f,s,n⟩,⟨w,g,k,e⟩,ne⟩
  exact ⟨_,_,w,m,a.symm ▸ e⟩

theorem Rank.strict (p : Rank x y a) (q : Rank i j b) (m : Lt x y i j) : mem a b := by
  obtain ⟨c,g,h,k⟩ := q
  obtain ⟨z,z'⟩ := (h _ _ c _ k).2 _ _ p.1 m
  obtain rfl := unique p ⟨p.1,g,h,z'⟩
  exact ((h _ _ c _ k).1 _).mpr ⟨_,_,p.1,m,z'⟩

theorem Rank.down (p : Rank x y a) (m : mem b a) : ∃ i j, Rank i j b ∧ Lt i j x y := by
  obtain ⟨c,g,h,k⟩ := p
  obtain ⟨i,j,r,s,t⟩ := ((h _ _ c _ k).1 _).mp m
  exact ⟨_,_,⟨r,g,h,t⟩,s⟩

theorem Rank.trans (p : Rank x y a) : Trans a := by
  intro z m v n
  obtain ⟨i,j,h,l⟩ := p.down m
  obtain ⟨u,w,k,t⟩ := h.down n
  exact k.strict p (t.trans l p.1)

theorem Rank.ord (p : Rank x y a) : Ord a := by
  refine ⟨p.trans,?_⟩
  intro z m
  obtain ⟨i,j,h,_⟩ := p.down m
  exact h.trans

theorem Rank.injective (p : Rank x y a) (q : Rank i j a) : x = i ∧ y = j := by
  rcases total p.1 q.1 with h|e|h
  · exact (irrefl _ (p.strict q h)).elim
  · exact e
  exact (irrefl _ (q.strict p h)).elim

def Bit (b x z : Obj A) :=
  Ord x ∧ ∃ y, Adjoin x x y ∧ Rank y b z

theorem bit_def (b : Obj A) (e : Expr Γ p) (f : Expr Γ q) :
    Def A Γ (fun z => Bit b (p z) (q z)) := by
  refine e.ordinal.and (exObj ?_)
  intro Y Δ π m y t
  exact (adjoin_def (e.comp m) (e.comp m) t.expr).and
    (rank_def t.expr (Expr.const _ _) (f.comp m))

theorem Bit.ord (p : Bit b x z) : Ord z := by
  obtain ⟨_,_,_,r⟩ := p
  exact r.ord

theorem Bit.injective (p : Bit b x z) (q : Bit d y z) : b = d ∧ x = y := by
  obtain ⟨o,u,a,h⟩ := p
  obtain ⟨t,v,e,l⟩ := q
  obtain ⟨rfl,rfl⟩ := h.injective l
  refine ⟨rfl,?_⟩
  have s : Levels.Before (V A) x u := ⟨(a _).mpr (.inr rfl),fun _ => (a _).mp⟩
  exact before_eq s ⟨(e _).mpr (.inr rfl),fun _ => (e _).mp⟩

theorem empty_le (p : Ord x) : mem (tag₀ A) x ∨ tag₀ A = x := by
  have k : Ord (tag₀ A) := member_ord (omega_ord _) ((numbers _ _).mpr ⟨_,rfl⟩)
  rcases compare _ _ k p with m|e|l
  · exact .inl m
  · exact .inr e
  exact (zero A _ l).elim

theorem bit (p : Ord x) (h : b = tag₀ A ∨ b = tag₁ A) : ∃ z, Bit b x z := by
  obtain ⟨y,o,m⟩ := ordinal_next p
  have e : Adjoin x x y := before_mem m o
  have k : mem b y ∨ b = y := by
    rcases h with rfl|rfl
    · exact empty_le o
    rcases empty_le p with u|rfl
    · have q : Ord (tag₁ A) := member_ord (omega_ord _) ((numbers _ _).mpr ⟨_,rfl⟩)
      rcases compare _ _ q o with r|rfl|s
      · exact .inl r
      · exact .inr rfl
      rcases (successor _ _ _).mp s with t|rfl
      · exact (zero A _ t).elim
      exact (zero A _ m.1).elim
    exact .inr (ext fun z => (successor A _ _).trans (e z).symm)
  obtain ⟨_,r⟩ := rank ⟨o,k⟩
  exact ⟨_,p,y,e,r⟩

def Join (x y z : Obj A) :=
  (∃ r, Rank x y r ∧ Bit (tag₀ A) r z) ∨
  (∃ r, Rank y x r ∧ Bit (tag₁ A) r z)

theorem join_def (e : Expr Γ p) (f : Expr Γ q) (h : Expr Γ l) :
    Def A Γ (fun z => Join (p z) (q z) (l z)) := by
  refine Def.or (exObj ?_) (exObj ?_)
  · intro Y Δ π m r k
    exact (rank_def (e.comp m) (f.comp m) k.expr).and (bit_def _ k.expr (h.comp m))
  intro Y Δ π m r k
  exact (rank_def (f.comp m) (e.comp m) k.expr).and (bit_def _ k.expr (h.comp m))

theorem Join.ord (p : Join x y z) : Ord z := by
  rcases p with ⟨_,_,h⟩|⟨_,_,h⟩ <;> exact h.ord

theorem Join.injective (p : Join x y z) (q : Join i j z) : x = i ∧ y = j := by
  rcases p with ⟨_,k,e⟩|⟨_,k,e⟩ <;> rcases q with ⟨_,h,f⟩|⟨_,h,f⟩
  · obtain ⟨_,rfl⟩ := e.injective f
    exact k.injective h
  · exact (tag₀₁ _ (e.injective f).1).elim
  · exact (tag₀₁ _ (f.injective e).1).elim
  obtain ⟨_,rfl⟩ := e.injective f
  exact (k.injective h).symm

theorem join (p : Ord x) (q : Ord y) : ∃ z, Join x y z := by
  by_cases k : mem y x ∨ y = x
  · obtain ⟨r,l⟩ := rank ⟨p,k⟩
    obtain ⟨_,h⟩ := bit l.ord (.inl rfl)
    exact ⟨_,.inl ⟨_,l,h⟩⟩
  have t : mem x y := (compare _ _ p q).resolve_right (fun h => k
    (h.elim (fun e => .inr e.symm) (fun u => .inl u)))
  obtain ⟨_,l⟩ := rank ⟨q,.inl t⟩
  obtain ⟨_,h⟩ := bit l.ord (.inr rfl)
  exact ⟨_,.inr ⟨_,l,h⟩⟩

#print axioms join
#print axioms Join.injective

end Triangle

end Build

end OmegaY.PTO.Gap.SetTree
