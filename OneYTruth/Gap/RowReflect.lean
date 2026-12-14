import OneYTruth.Gap.HistoryScan

/-!
# Reading externally fixed formulas in an internal truth table

For a finite formula of the pure membership language we build a code
inside a given head. Assignment indices are allocated by appending the
new variable at the end of the current tuple. The result applies to
all levels and all assignments in a certified row, without requiring
that those assignments have externally standard lengths.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g : U}

namespace Parse

theorem node_exists (H : HeadData V) (n : U) (k : ℕ) (p : U) :
    ∃ f, Node V f n k p := by
  obtain ⟨c,h,_⟩ := Check.in_omega H k
  obtain ⟨b,u⟩ := pair_exists H c p
  obtain ⟨f,q⟩ := pair_exists H n b
  exact ⟨f,b,c,q,u,h⟩

theorem well_add (H : HeadData V) (h : Tree V d) (l : FiniteOrd V n)
    (k : Shape V d f n p) : Well V f n := by
  obtain ⟨b,e⟩ := add_exists H d f
  have sub z (m : Mem V z d) := (e _).mpr (.inl m)
  refine ⟨k.arity,b,(e _).mpr (.inr rfl),fun u m => ?_⟩
  rcases (e u).mp m with r|rfl
  · exact (h u r).mono sub
  exact ⟨n,p,l,k.mono sub⟩

theorem well_atom (H : HeadData V) (l : FiniteOrd V n)
    (k : Node V f n 0 p ∨ Node V f n 1 p) (q : Graph.Pair V p i j)
    (m : Mem V i n) (r : Mem V j n) : Well V f n := by
  obtain ⟨b,_,emp⟩ := H.least.1.1
  exact well_add H (d := b) (p := p) (fun z w => (emp z w).elim) l
    (.inl ⟨k,i,j,q,m,r⟩)

theorem well_not (H : HeadData V) (l : FiniteOrd V n) (k : Node V f n 2 p)
    (q : Well V p n) : Well V f n := by
  obtain ⟨e,d,m,r⟩ := q
  exact well_add H r l (p := p) (.inr (.inl ⟨k,m,e⟩))

theorem well_and (H : HeadData V) (l : FiniteOrd V n) (k : Node V f n 3 p)
    (q : Graph.Pair V p x y) (hx : Well V x n) (hy : Well V y n) : Well V f n := by
  obtain ⟨a,s,u,b⟩ := hx
  obtain ⟨c,t,v,g⟩ := hy
  obtain ⟨d,e⟩ := Parse.Descent.join_obj (H.base _ .union) (H.base _ .pair) s t
  have ls (z) (m : Mem V z s) := (e z).mpr (.inl m)
  have rs (z) (m : Mem V z t) := (e z).mpr (.inr m)
  have ok (z) (m : Mem V z d) : Good V d z :=
    ((e z).mp m).elim (fun r => (b _ r).mono ls) (fun r => (g _ r).mono rs)
  exact well_add H ok l (p := p) (.inr (.inr (.inl ⟨k,x,y,q,⟨ls x u,a⟩,rs y v,c⟩)))

theorem well_ex (H : HeadData V) (l : FiniteOrd V n) (k : Node V f n 4 p)
    (e : Check.Succ V n b) (q : Well V p b) : Well V f n := by
  obtain ⟨r,d,m,a⟩ := q
  exact well_add H a l (p := p) (.inr (.inr (.inr ⟨k,b,e,m,r⟩)))

end Parse

namespace Truth

def At (V : ℕ → U → U → Prop) (a d t p v : U) : ℕ → Prop
  | 0 => Atom V false p v
  | 1 => Atom V true p v
  | 2 => ¬Graph.Entry V t p v
  | 3 => Conj V t p v
  | 4 => SomeValue V a d t p v
  | _ => False

theorem eval_iff (H : HeadData V) {k : ℕ} (node : Node V f n k p) :
    Eval V a d t f v n ↔ At V a d t p v k := by
  constructor
  · rintro ⟨u,h⟩
    rcases h with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;>
      obtain ⟨_,rfl,rfl⟩ := node.unique H q <;> exact e
  intro h
  refine ⟨p,?_⟩
  match k with
  | 0 => exact .inl ⟨node,h⟩
  | 1 => exact .inr (.inl ⟨node,h⟩)
  | 2 => exact .inr (.inr (.inl ⟨node,h⟩))
  | 3 => exact .inr (.inr (.inr (.inl ⟨node,h⟩)))
  | 4 => exact .inr (.inr (.inr (.inr ⟨node,h⟩)))
  | _+5 => exact False.elim h

theorem atom_iff (b : Bool) (pair : Graph.Pair V p i j) (len : Graph.OnDomain V v n)
    (h : Graph.Entry V v i x) (k : Graph.Entry V v j y) :
    Atom V b p v ↔ if b then Mem V x y else x = y := by
  constructor
  · rintro ⟨r,s,a,c,q,u,w,e⟩
    obtain ⟨rfl,rfl⟩ := pair.injective q
    obtain rfl := len.single h u
    obtain rfl := len.single k w
    exact e
  exact fun e => ⟨i,j,x,y,pair,h,k,e⟩

theorem conj_iff (pair : Graph.Pair V p i j) :
    Conj V t p v ↔ Graph.Entry V t i v ∧ Graph.Entry V t j v := by
  constructor
  · rintro ⟨r,s,q,u,w⟩
    obtain ⟨rfl,rfl⟩ := pair.injective q
    exact ⟨u,w⟩
  exact fun e => ⟨i,j,pair,e⟩

def Match (V : ℕ → U → U → Prop) (a v : U) (σ : ℕ → U) (ρ : ℕ → Inside V a) :=
  ∀ i, Graph.Entry V v (σ i) (ρ i).val

def Interprets (V : ℕ → U → U → Prop) (a d t n : U) (q : Formula) (σ : ℕ → U) (f : U) :=
  Well V f n ∧ ∀ v, Mem V v d → Graph.OnDomain V v n → ∀ ρ, Match V a v σ ρ →
    (Graph.Entry V t f v ↔ EdgeCode.Sat (inner V a) q ρ)

def Represents (V : ℕ → U → U → Prop) (a d t : U) (q : Formula) :=
  ∀ n, FiniteOrd V n → ∀ σ, (∀ i, Mem V (σ i) n) → ∃ f, Interprets V a d t n q σ f

theorem represented_eq (H : HeadData V) (r : RowTest V a d t) (i j : ℕ) :
    Represents V a d t (.eq i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := pair_exists H (σ i) (σ j)
  obtain ⟨f,s⟩ := node_exists H n 0 p
  have u := well_atom H l (.inl s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,eval_iff H s]
  exact (atom_iff false h g (e i) (e j)).trans Subtype.val_inj

theorem represented_mem (H : HeadData V) (r : RowTest V a d t) (i j : ℕ) :
    Represents V a d t (bel i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := pair_exists H (σ i) (σ j)
  obtain ⟨f,s⟩ := node_exists H n 1 p
  have u := well_atom H l (.inr s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,eval_iff H s]
  exact atom_iff true h g (e i) (e j)


theorem represented_not (H : HeadData V) (r : RowTest V a d t)
    {q : Formula} (h : Represents V a d t q) : Represents V a d t (.neg q) := by
  intro n l σ m
  obtain ⟨p,u,e⟩ := h n l σ m
  obtain ⟨f,s⟩ := node_exists H n 2 p
  have k := well_not H l s u
  refine ⟨f,k,fun v b g ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,k⟩,eval_iff H s]
  exact not_congr (e v b g ρ a)

theorem represented_and (H : HeadData V) (r : RowTest V a d t)
    {q u : Formula} (h : Represents V a d t q) (k : Represents V a d t u) :
    Represents V a d t (.and q u) := by
  intro n l σ m
  obtain ⟨x,z,e⟩ := h n l σ m
  obtain ⟨y,g,b⟩ := k n l σ m
  obtain ⟨p,w⟩ := pair_exists H x y
  obtain ⟨f,s⟩ := node_exists H n 3 p
  have c := well_and H l s w z g
  refine ⟨f,c,fun v p j ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨p,j,c⟩,eval_iff H s]
  exact (conj_iff w).trans (and_congr (e v p j ρ a) (b v p j ρ a))

theorem finite_succ (H : HeadData V) (l : FiniteOrd V n) :
    ∃ m, Check.Succ V n m ∧ FiniteOrd V m := by
  obtain ⟨m,b,s⟩ := H.least.1.2 _ (l _ H.least.1)
  exact ⟨m,s,fun w h => H.least.2 w h _ b⟩

theorem Match.next (H : HeadData V) (i : ℕ) (u : Inside V a)
    {σ : ℕ → U} {ρ : ℕ → Inside V a} (h : Match V a v σ ρ) (g : Graph.OnDomain V v n)
    (step : Val.Append V v u.val b) : Match V a b (update σ i n) (update ρ i u) := by
  intro j
  apply (step.entry H g).mpr
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne e,update_of_ne e]
  exact .inl (h j)

theorem push_length (H : HeadData V) (r : RowTest V a d t)
    (m : Mem V b d) (g : Graph.OnDomain V v n) (s : Check.Succ V n p)
    (h : Val.Append V v x b) : Graph.OnDomain V b p := by
  obtain ⟨k,_,l,_⟩ := (r.1.1 _).mp m
  obtain rfl := Check.ext H k p fun z => (h.length H g l z).trans (s z).symm
  exact l

theorem represented_ex (H : HeadData V) (r : RowTest V a d t)
    (i : ℕ) {q : Formula} (h : Represents V a d t q) : Represents V a d t (.ex i q) := by
  intro n l σ m
  obtain ⟨w,c,e⟩ := finite_succ H l
  obtain ⟨p,hp,b⟩ := h w e (update σ i n) (by
    intro j
    apply (c _).mpr
    by_cases u : j = i
    · subst j; simp
    rw [update_of_ne u]
    exact .inl (m _))
  obtain ⟨f,s⟩ := node_exists H n 4 p
  have k := well_ex H l s c hp
  refine ⟨f,k,fun v d0 g ρ a0 => ?_⟩
  rw [r.2.2 _ _ _ ⟨d0,g,k⟩,eval_iff H s]
  change SomeValue V a d t p v ↔ ∃ x, EdgeCode.Sat (inner V a) q (update ρ i x)
  constructor
  · rintro ⟨x,u,y,z,j,u'⟩
    exact ⟨⟨x,y⟩,(b _ z (push_length H r z g c j) _
      (a0.next H i ⟨x,y⟩ g j)).mp u'⟩
  rintro ⟨x,h⟩
  obtain ⟨u,z,j⟩ := r.1.2.2 _ d0 _ x.property
  exact ⟨x.val,u,x.property,z,j,(b _ z (push_length H r z g c j) _
    (a0.next H i x g j)).mpr h⟩

theorem represent (H : HeadData V) (r : RowTest V a d t) {q : Formula}
    (m : Matrix false q) : Represents V a d t q := by
  induction m with
  | eq i j => exact represented_eq H r i j
  | mem i j => exact represented_mem H r i j
  | neg _ ih => exact represented_not H r ih
  | both _ _ ih jh => exact represented_and H r ih jh
  | exists' i _ _ ih => exact represented_ex H r i ih
  | bd i j _ _ ih =>
    exact represented_ex H r i (represented_and H r (represented_mem H r i j) ih)


theorem start (r : RowTest V a d t) :
    ∃ v n, Mem V v d ∧ Graph.OnDomain V v n ∧ FiniteOrd V n := by
  obtain ⟨v,z,_⟩ := r.1.2.1
  obtain ⟨n,h,l,_⟩ := (r.1.1 v).mp z
  exact ⟨v,n,z,l,h⟩

/-- The parameter occupies slot 8. All other free positions denote
the distinguished variable of the set definition. -/
def singletonEnv (x i : Inside V a) := update (fun _ => x) 8 i

theorem one_param (H : HeadData V) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t) (i : Inside V a)
    {q : Formula} (m : Matrix false q) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val = z ∧ EdgeCode.Sat (inner V a) q (singletonEnv x i) := by
  obtain ⟨v,n,w,l,_⟩ := start r
  obtain ⟨v',n',w',_,l',h',s,e,_⟩ := r.1.push H w l i.property
  obtain ⟨k,c,hk⟩ := finite_succ H h'
  let σ := update (fun _ => n') 8 n
  obtain ⟨f,p,u⟩ := represent H r m k hk σ (by
    intro j
    apply (c _).mpr
    by_cases h : j = 8
    · subst j; exact .inl ((s _).mpr (.inr rfl))
    exact .inr (update_of_ne h _ _))
  obtain ⟨g,y,o⟩ := next.2 f v' ⟨w',n',k,l',c,p⟩
  have fit (x : Inside V a) {v'' : U} (j : Val.Append V v' x.val v'') :
      Match V a v'' σ (singletonEnv x i) := by
    intro t
    apply (j.entry H l').mpr
    by_cases b : t = 8
    · subst t; exact .inl e
    simp [σ,singletonEnv,b]
  refine ⟨g,y,fun z => ?_⟩
  rw [o z]
  constructor
  · rintro ⟨b,z',a',h,e⟩
    exact ⟨⟨z,b⟩,rfl,(u _ a' (push_length H r a' l' c h) _
      (fit ⟨z,b⟩ h)).mp e⟩
  rintro ⟨x,rfl,t⟩
  obtain ⟨z,a',j⟩ := r.1.2.2 _ w' _ x.property
  exact ⟨x.property,z,a',j,(u _ a' (push_length H r a' l' c j) _ (fit x j)).mpr t⟩

theorem scan_placed (H : HeadData V) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t) (tr : Head.Trans V a)
    (w : Mem V H.omega a) (s : Inside.Syntax V a) (mi : Mem V i a) :
    ∃ g, Mem V g b ∧ Pool V a i g := by
  let u : Inside V a := ⟨i,mi⟩
  obtain ⟨g,m,p⟩ := one_param H r next u scan_matrix
  refine ⟨g,m,fun z => ?_⟩
  rw [p]
  constructor
  · rintro ⟨x,rfl,h⟩
    exact (hit_iff H tr w s u x).mp ((scan_real _).mp h)
  rintro ⟨j,k,y,l,q,v,e⟩
  let x : Inside V a := ⟨z,tr _ q _ e⟩
  exact ⟨x,rfl,(scan_real _).mpr ((hit_iff H tr w s u x).mpr ⟨j,k,y,l,q,v,e⟩)⟩

#print axioms represent
#print axioms one_param
#print axioms scan_placed

end Truth
end OmegaY.PTO.Gap.Thin
