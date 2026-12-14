import OneYTruth.Gap.SetTreeHistory
import OneYTruth.Gap.RowParams

/-!
# Fixed formulas in an internal truth set

A version of RowReflect for the countable background. In place of
a pre-existing thin head we use the verified arithmetic copy of
omega and the local valuation and graph operations.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}


open Thin Reduct

namespace Fixed
open Thin.Truth Parse

variable {a d f n p v t s b i j x y z g : Obj A}

theorem tag_exists (A : Arithmetic W D) (k : ℕ) :
    ∃ c, Check.NatAt (V A) k c ∧ mem c (omega A) := by
  induction k with
  | zero => exact ⟨_,zero A,(numbers _ _).mpr ⟨_,rfl⟩⟩
  | succ k ih =>
    obtain ⟨c,h,m⟩ := ih
    obtain ⟨i,rfl⟩ := (numbers _ _).mp m
    exact ⟨_,⟨_,h,successor A i⟩,(numbers _ _).mpr ⟨_,rfl⟩⟩

theorem tag_unique {k j : ℕ} (h : Check.NatAt (V A) k x) (l : Check.NatAt (V A) j x) :
    k = j := by
  induction k generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨u,_,s⟩ := l
      exact (h u ((s u).mpr (.inr rfl))).elim
  | succ k ih =>
    obtain ⟨u,p,s⟩ := h
    cases j with
    | zero => exact (l u ((s u).mpr (.inr rfl))).elim
    | succ j =>
      obtain ⟨v,q,t⟩ := l
      have e : u = v := by
        rcases (t _).mp ((s _).mpr (.inr rfl)) with m|m
        · rcases (s _).mp ((t _).mpr (.inr rfl)) with w|w
          · exact (strict u ((direct_below m).trans (direct_below w))).elim
          exact w.symm
        exact m
      subst v
      exact congrArg Nat.succ (ih p q)

theorem node_unique {k j : ℕ} {m q : Obj A}
    (l : Node (V A) f n k p) (r : Node (V A) f m j q) : n = m ∧ k = j ∧ p = q := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,x,y,z⟩ := r
  obtain ⟨e,rfl⟩ := a.injective x
  obtain ⟨rfl,u⟩ := b.injective y
  exact ⟨e,tag_unique c z,u⟩

theorem pair_exists (x y : Obj A) : ∃ z, Graph.Pair (V A) z x y :=
  ⟨_,pair_iff.mpr rfl⟩

theorem add_exists (x y : Obj A) :
    ∃ z, ∀ u, Mem (V A) u z ↔ Mem (V A) u x ∨ u = y := adjoin x y

theorem entry (step : Val.Append (V A) v x b) (l : Graph.OnDomain (V A) v n) :
    Graph.Entry (V A) b i y ↔ Graph.Entry (V A) v i y ∨ i = n ∧ y = x := by
  obtain ⟨u,_,e,_,q⟩ := step
  obtain rfl := same_length l e
  exact adjoin_entry (fun z => (q z).trans (or_congr Iff.rfl pair_iff)) _ _

theorem length {k : Obj A} (step : Val.Append (V A) v x b) (l : Graph.OnDomain (V A) v n)
    (w : Graph.OnDomain (V A) b k) : Check.Succ (V A) n k := by
  intro z
  constructor
  · intro h
    obtain ⟨y,e,_⟩ := w.2 z h
    rcases (entry step l).mp e with p|⟨p,_⟩
    · exact .inl (l.domain p)
    · exact .inr p
  · rintro (h|rfl)
    · obtain ⟨y,e,_⟩ := l.2 z h
      exact w.domain ((entry step l).mpr (.inl e))
    · exact w.domain ((entry step l).mpr (.inr ⟨rfl,rfl⟩))

theorem push (c : Val.Domain (V A) a b) (vIn : Mem (V A) v b)
    (len : Graph.OnDomain (V A) v n) (xIn : Mem (V A) x a) :
    ∃ v' m, Mem (V A) v' b ∧ Val.Append (V A) v x v' ∧ Graph.OnDomain (V A) v' m ∧
      Val.Finite (V A) m ∧ Check.Succ (V A) n m ∧ Graph.Entry (V A) v' n x ∧
      ∀ i y, Graph.Entry (V A) v i y → Graph.Entry (V A) v' i y := by
  obtain ⟨v',e,p⟩ := c.2.2 _ vIn x xIn
  obtain ⟨m,num,g,_⟩ := (c.1 _).mp e
  exact ⟨v',m,e,p,g,num,length p len g,(entry p len).mpr (.inr ⟨rfl,rfl⟩),
    fun i y k => (entry p len).mpr (.inl k)⟩

theorem node_exists (n : Obj A) (k : ℕ) (p : Obj A) :
    ∃ f, Node (V A) f n k p := by
  obtain ⟨c,h,_⟩ := tag_exists A k
  obtain ⟨b,u⟩ := pair_exists c p
  obtain ⟨f,q⟩ := pair_exists n b
  exact ⟨f,b,c,q,u,h⟩

theorem well_add (h : Tree (V A) d) (l : FiniteOrd (V A) n)
    (k : Shape (V A) d f n p) : Well (V A) f n := by
  obtain ⟨b,e⟩ := add_exists d f
  have sub z (m : Mem (V A) z d) := (e _).mpr (.inl m)
  refine ⟨k.arity,b,(e _).mpr (.inr rfl),fun u m => ?_⟩
  rcases (e u).mp m with r|rfl
  · exact (h u r).mono sub
  exact ⟨n,p,l,k.mono sub⟩

theorem well_atom (l : FiniteOrd (V A) n)
    (k : Node (V A) f n 0 p ∨ Node (V A) f n 1 p) (q : Graph.Pair (V A) p i j)
    (m : Mem (V A) i n) (r : Mem (V A) j n) : Well (V A) f n := by
  obtain ⟨b,_,emp⟩ := (least A).1.1
  exact well_add (d := b) (p := p) (fun z w => (emp z w).elim) l
    (.inl ⟨k,i,j,q,m,r⟩)

theorem well_not (l : FiniteOrd (V A) n) (k : Node (V A) f n 2 p)
    (q : Well (V A) p n) : Well (V A) f n := by
  obtain ⟨e,d,m,r⟩ := q
  exact well_add r l (p := p) (.inr (.inl ⟨k,m,e⟩))

theorem well_and (l : FiniteOrd (V A) n) (k : Node (V A) f n 3 p)
    (q : Graph.Pair (V A) p x y) (hx : Well (V A) x n) (hy : Well (V A) y n) : Well (V A) f n := by
  obtain ⟨a,s,u,b⟩ := hx
  obtain ⟨c,t,v,g⟩ := hy
  obtain ⟨d,e⟩ := Parse.Descent.join_obj (basic A true _ .union) (basic A true _ .pair) s t
  have ls (z) (m : Mem (V A) z s) := (e z).mpr (.inl m)
  have rs (z) (m : Mem (V A) z t) := (e z).mpr (.inr m)
  have ok (z) (m : Mem (V A) z d) : Good (V A) d z :=
    ((e z).mp m).elim (fun r => (b _ r).mono ls) (fun r => (g _ r).mono rs)
  exact well_add ok l (p := p) (.inr (.inr (.inl ⟨k,x,y,q,⟨ls x u,a⟩,rs y v,c⟩)))

theorem well_ex (l : FiniteOrd (V A) n) (k : Node (V A) f n 4 p)
    (e : Check.Succ (V A) n b) (q : Well (V A) p b) : Well (V A) f n := by
  obtain ⟨r,d,m,a⟩ := q
  exact well_add a l (p := p) (.inr (.inr (.inr ⟨k,b,e,m,r⟩)))

theorem eval_iff {k : ℕ} (node : Node (V A) f n k p) :
    Eval (V A) a d t f v n ↔ At (V A) a d t p v k := by
  constructor
  · rintro ⟨u,h⟩
    rcases h with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;>
      obtain ⟨_,rfl,rfl⟩ := node_unique node q <;> exact e
  intro h
  refine ⟨p,?_⟩
  match k with
  | 0 => exact .inl ⟨node,h⟩
  | 1 => exact .inr (.inl ⟨node,h⟩)
  | 2 => exact .inr (.inr (.inl ⟨node,h⟩))
  | 3 => exact .inr (.inr (.inr (.inl ⟨node,h⟩)))
  | 4 => exact .inr (.inr (.inr (.inr ⟨node,h⟩)))
  | _+5 => exact False.elim h

theorem represented_eq (r : RowTest (V A) a d t) (i j : ℕ) :
    Represents (V A) a d t (.eq i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := pair_exists (σ i) (σ j)
  obtain ⟨f,s⟩ := node_exists n 0 p
  have u := well_atom l (.inl s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,eval_iff s]
  exact (atom_iff false h g (e i) (e j)).trans Subtype.val_inj

theorem represented_mem (r : RowTest (V A) a d t) (i j : ℕ) :
    Represents (V A) a d t (bel i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := pair_exists (σ i) (σ j)
  obtain ⟨f,s⟩ := node_exists n 1 p
  have u := well_atom l (.inr s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,eval_iff s]
  exact atom_iff true h g (e i) (e j)


theorem represented_not (r : RowTest (V A) a d t)
    {q : Formula} (h : Represents (V A) a d t q) : Represents (V A) a d t (.neg q) := by
  intro n l σ m
  obtain ⟨p,u,e⟩ := h n l σ m
  obtain ⟨f,s⟩ := node_exists n 2 p
  have k := well_not l s u
  refine ⟨f,k,fun v b g ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,k⟩,eval_iff s]
  exact not_congr (e v b g ρ a)

theorem represented_and (r : RowTest (V A) a d t)
    {q u : Formula} (h : Represents (V A) a d t q) (k : Represents (V A) a d t u) :
    Represents (V A) a d t (.and q u) := by
  intro n l σ m
  obtain ⟨x,z,e⟩ := h n l σ m
  obtain ⟨y,g,b⟩ := k n l σ m
  obtain ⟨p,w⟩ := pair_exists x y
  obtain ⟨f,s⟩ := node_exists n 3 p
  have c := well_and l s w z g
  refine ⟨f,c,fun v p j ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨p,j,c⟩,eval_iff s]
  exact (conj_iff w).trans (and_congr (e v p j ρ a) (b v p j ρ a))

theorem finite_succ (l : FiniteOrd (V A) n) :
    ∃ m, Check.Succ (V A) n m ∧ FiniteOrd (V A) m := by
  obtain ⟨m,b,s⟩ := (least A).1.2 _ (l _ (least A).1)
  exact ⟨m,s,fun w h => (least A).2 w h _ b⟩

theorem match_next (i : ℕ) (u : Inside (V A) a)
    {σ : ℕ → Obj A} {ρ : ℕ → Inside (V A) a} (h : Truth.Match (V A) a v σ ρ) (g : Graph.OnDomain (V A) v n)
    (step : Val.Append (V A) v u.val b) : Truth.Match (V A) a b (update σ i n) (update ρ i u) := by
  intro j
  apply (entry step g).mpr
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne e,update_of_ne e]
  exact .inl (h j)

theorem push_length (r : RowTest (V A) a d t)
    (m : Mem (V A) b d) (g : Graph.OnDomain (V A) v n) (s : Check.Succ (V A) n p)
    (h : Val.Append (V A) v x b) : Graph.OnDomain (V A) b p := by
  obtain ⟨k,_,l,_⟩ := (r.1.1 _).mp m
  obtain rfl := ext fun z => (length h g l z).trans (s z).symm
  exact l

theorem represented_ex (r : RowTest (V A) a d t)
    (i : ℕ) {q : Formula} (h : Represents (V A) a d t q) : Represents (V A) a d t (.ex i q) := by
  intro n l σ m
  obtain ⟨w,c,e⟩ := finite_succ l
  obtain ⟨p,hp,b⟩ := h w e (update σ i n) (by
    intro j
    apply (c _).mpr
    by_cases u : j = i
    · subst j; simp
    rw [update_of_ne u]
    exact .inl (m _))
  obtain ⟨f,s⟩ := node_exists n 4 p
  have k := well_ex l s c hp
  refine ⟨f,k,fun v d0 g ρ a0 => ?_⟩
  rw [r.2.2 _ _ _ ⟨d0,g,k⟩,eval_iff s]
  change SomeValue (V A) a d t p v ↔ ∃ x, EdgeCode.Sat (inner (V A) a) q (update ρ i x)
  constructor
  · rintro ⟨x,u,y,z,j,u'⟩
    exact ⟨⟨x,y⟩,(b _ z (push_length r z g c j) _
      (match_next i ⟨x,y⟩ a0 g j)).mp u'⟩
  rintro ⟨x,h⟩
  obtain ⟨u,z,j⟩ := r.1.2.2 _ d0 _ x.property
  exact ⟨x.val,u,x.property,z,j,(b _ z (push_length r z g c j) _
    (match_next i x a0 g j)).mpr h⟩

theorem represent (r : RowTest (V A) a d t) {q : Formula}
    (m : Matrix false q) : Represents (V A) a d t q := by
  induction m with
  | eq i j => exact represented_eq r i j
  | mem i j => exact represented_mem r i j
  | neg _ ih => exact represented_not r ih
  | both _ _ ih jh => exact represented_and r ih jh
  | exists' i _ _ ih => exact represented_ex r i ih
  | bd i j _ _ ih =>
    exact represented_ex r i (represented_and r (represented_mem r i j) ih)


variable {q : Formula}
theorem list_params (r : RowTest (V A) a d t)
    (p : ℕ → Inside (V A) a) (k : ℕ) :
    ∃ v n, Mem (V A) v d ∧ Graph.OnDomain (V A) v n ∧ FiniteOrd (V A) n ∧
      ∃ e : ℕ → Obj A, ∀ j, j < k → Graph.Entry (V A) v (e j) (p j).val := by
  induction k with
  | zero =>
    obtain ⟨v,n,w,l,h⟩ := start r
    exact ⟨v,n,w,l,h,fun _ => n,fun j e => (Nat.not_lt_zero _ e).elim⟩
  | succ k ih =>
    obtain ⟨v,n,w,l,_,e,h⟩ := ih
    obtain ⟨v',n',w',_,l',h',_,s,g⟩ := push r.1 w l (p k).property
    refine ⟨v',n',w',l',h',update e k n,fun j b => ?_⟩
    rcases (Nat.lt_succ_iff.mp b).lt_or_eq with a|rfl
    · rw [update_of_ne a.ne]; exact g _ _ (h j a)
    rwa [update_self]

theorem comprehension (r : RowTest (V A) a d t)
    (next : Levels.Def (V A) (tests (V A)) b a d t)
    (σ : Inside (V A) a → ℕ → Inside (V A) a) (p : ℕ → Inside (V A) a)
    (fit : ∀ j, j < width q → (∀ x, σ x j = x) ∨ (∀ x, σ x j = p j))
    (m : Matrix false q) :
    ∃ g, Mem (V A) g b ∧ ∀ z, Mem (V A) z g ↔
      ∃ x : Inside (V A) a, x.val = z ∧ EdgeCode.Sat (inner (V A) a) q (σ x) := by
  classical
  obtain ⟨v,n,w,l,h,e,s⟩ := list_params r p (width q)
  obtain ⟨k,c,hk⟩ := finite_succ h
  let choose := fun j => j < width q ∧ ∀ x, σ x j = p j
  let slot := fun j => if choose j then e j else n
  let ρ := fun x j => if choose j then p j else x
  obtain ⟨f,u,y⟩ := represent r m k hk slot (by
    intro j
    apply (c _).mpr
    unfold slot
    split
    · next a => exact .inl (l.domain (s j a.1))
    exact .inr rfl)
  obtain ⟨g,a',o⟩ := next.2 f v ⟨w,n,k,l,c,u⟩
  have valid (x : Inside (V A) a) {z : Obj A} (ad : Mem (V A) z d) (ap : Val.Append (V A) v x.val z) :
      Graph.Entry (V A) t f z ↔ EdgeCode.Sat (inner (V A) a) q (σ x) := by
    have ma : Truth.Match (V A) a z slot (ρ x) := by
      intro j
      apply (entry ap l).mpr
      simp only [slot,ρ]
      split
      · next a => exact .inl (s _ a.1)
      exact .inr ⟨rfl,rfl⟩
    refine (y _ ad (push_length r ad l c ap) _ ma).trans ?_
    apply (Ren.identity q).transfer _ (fun _ _ => rfl)
    intro i o
    have l := BoundedDef.free_lt o
    change ρ x i = σ x i
    unfold ρ
    split
    · next a => exact (a.2 x).symm
    next a => exact ((fit _ l).resolve_right fun e => a ⟨l,e⟩) x |>.symm
  refine ⟨g,a',fun z => (o z).trans ?_⟩
  constructor
  · rintro ⟨l,u,k,j,w⟩
    exact ⟨⟨z,l⟩,rfl,(valid ⟨z,l⟩ k j).mp w⟩
  rintro ⟨x,rfl,q⟩
  obtain ⟨z,u,b⟩ := r.1.2.2 _ w _ x.property
  exact ⟨x.property,z,u,b,(valid x u b).mpr q⟩


#print axioms comprehension
end Fixed

end OmegaY.PTO.Gap.SetTree
