import OneYTruth.Gap.NameListAmbient
import OneYTruth.Gap.TruthUnique

/-! Direct subformulas of internal codes. Their arities are determined
by the parent's arity and tag. All occurrence tests are uniform pure
formulas, independent of the particular model. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
open Reduct Function OldDef Parse
open NameCode (pos pos_inj pos_bump pos_mem)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {f p q a b c x y d : Old V} {n m i j : Num V} {u v : ℕ}

def Child (V : ℕ → U → U → Prop) (f x : U) :=
  ∃ n, Node V f n 2 x ∨ Node V f n 4 x ∨
    ∃ p, Node V f n 3 p ∧ ∃ y z, Graph.Pair V p y z ∧ (x = y ∨ x = z)

theorem child_neg (h : Node (part V) f a 2 p) : Child (part V) f p :=
  ⟨_,.inl h⟩

theorem child_ex (h : Node (part V) f a 4 p) : Child (part V) f p :=
  ⟨_,.inr (.inl h)⟩

theorem child_left (h : Node (part V) f a 3 p) (r : Graph.Pair (part V) p x y) :
    Child (part V) f x := ⟨_,.inr (.inr ⟨_,h,_,_,r,.inl rfl⟩)⟩

theorem child_right (h : Node (part V) f a 3 p) (r : Graph.Pair (part V) p x y) :
    Child (part V) f y := ⟨_,.inr (.inr ⟨_,h,_,_,r,.inr rfl⟩)⟩

theorem same (H : HeadData V) (l : Node (part V) f a u p)
    (r : Node (part V) f b v q) : a = b ∧ u = v ∧ p = q := by
  let e := Parse.Bound.includeHead H
  obtain ⟨h,t,s⟩ := Node.unique H ((e.node _ _ _ _).mp l) ((e.node _ _ _ _).mp r)
  exact ⟨e.e.injective h,t,e.e.injective s⟩

theorem args (H : HeadData V) (l : Good (part V) d f)
    (h : Node (part V) f a u p) : Args (part V) d a p u := by
  obtain ⟨_,_,_,g⟩ := l
  rcases g with ⟨q|q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;>
    obtain ⟨rfl,rfl,rfl⟩ := same H h q <;> exact e

theorem child_mem (H : HeadData V) (l : Good (part V) d f)
    (h : Child (part V) f x) : Mem (part V) x d := by
  rcases h with ⟨_,h|h|⟨p,h,y,z,r,e⟩⟩
  · exact (args H l h).1
  · obtain ⟨_,_,m,_⟩ := args H l h
    exact m
  obtain ⟨_,_,s,b,c⟩ := args H l h
  obtain ⟨rfl,rfl⟩ := r.injective s
  rcases e with rfl|rfl
  · exact b.1
  exact c.1

theorem child_path (H : HeadData V) (h : Child (part V) f x) :
    Parse.Descent.Path V 4 f.val x.val ∨ Parse.Descent.Path V 6 f.val x.val := by
  let e := Parse.Bound.includeHead H
  rcases h with ⟨_,h|h|⟨p,h,y,z,r,l⟩⟩
  · exact .inl (((e.node _ _ _ _).mp h).down (i:=0) rfl)
  · exact .inl (((e.node _ _ _ _).mp h).down (i:=0) rfl)
  have w := ((e.node _ _ _ _).mp h)
  have t := (Image.pair_part H _ _ _).mp r
  rcases l with rfl|rfl
  · exact .inr (w.down (i:=2) (Parse.Descent.below (k:=0) t (.inl rfl) rfl))
  exact .inr (w.down (i:=2) (Parse.Descent.below (k:=0) t (.inr rfl) rfl))

theorem well_args (H : HeadData V) (l : Well (part V) f a)
    (h : Node (part V) f a u p) :
    ∃ d, Args (part V) d a p u ∧ ∀ z, Mem (part V) z d → Good (part V) d z := by
  obtain ⟨_,d,m,g⟩ := l
  exact ⟨d,args H (g _ m) h,g⟩

theorem well_neg (H : HeadData V) (l : Well (part V) f a)
    (h : Node (part V) f a 2 p) : Well (part V) p a := by
  obtain ⟨_,e,g⟩ := well_args H l h
  exact Parse.Child.well e g

theorem well_and (H : HeadData V) (l : Well (part V) f a)
    (h : Node (part V) f a 3 p) (r : Graph.Pair (part V) p x y) :
    Well (part V) x a ∧ Well (part V) y a := by
  obtain ⟨_,⟨_,_,s,u,v⟩,g⟩ := well_args H l h
  obtain ⟨rfl,rfl⟩ := r.injective s
  exact ⟨u.well g,v.well g⟩

theorem well_ex (H : HeadData V) (l : Well (part V) f (pos H n))
    (h : Node (part V) f (pos H n) 4 p) : Well (part V) p (pos H (bump H n)) := by
  obtain ⟨_,⟨_,s,u⟩,g⟩ := well_args H l h
  have eq := Image.ext H.model fun z => (s z).trans (pos_bump H n z).symm
  exact eq ▸ u.well g

theorem well_leaf (H : HeadData V) (l : Well (part V) f (pos H n)) (t : u = 0 ∨ u = 1)
    (h : Node (part V) f (pos H n) u p) :
    ∃ i j, Graph.Pair (part V) p (pos H i) (pos H j) ∧
      cast H i < cast H n ∧ cast H j < cast H n := by
  obtain ⟨d,e,_⟩ := well_args H l h
  have y : Leaf (part V) (pos H n) p := by rcases t with rfl|rfl <;> exact e
  obtain ⟨_,_,r,m,w⟩ := y
  obtain ⟨i,rfl,li⟩ := pos_mem H _ m
  obtain ⟨j,rfl,lj⟩ := pos_mem H _ w
  exact ⟨i,j,r,li,lj⟩

theorem parts (H : HeadData V) (l : Well (part V) f (pos H n)) :
    (∃ p i j, (Node (part V) f (pos H n) 0 p ∨ Node (part V) f (pos H n) 1 p) ∧
      Graph.Pair (part V) p (pos H i) (pos H j) ∧ cast H i < cast H n ∧ cast H j < cast H n) ∨
    (∃ p, Node (part V) f (pos H n) 2 p ∧ Well (part V) p (pos H n)) ∨
    (∃ p x y, Node (part V) f (pos H n) 3 p ∧ Graph.Pair (part V) p x y ∧
      Well (part V) x (pos H n) ∧ Well (part V) y (pos H n)) ∨
    ∃ p, Node (part V) f (pos H n) 4 p ∧ Well (part V) p (pos H (bump H n)) := by
  obtain ⟨_,_,p,h,_⟩ := l.root
  rcases h with ⟨q|q,_⟩|⟨q,_⟩|⟨q,x,y,r,_⟩|⟨q,_⟩
  · obtain ⟨i,j,r⟩ := well_leaf H l (.inl rfl) q
    exact .inl ⟨p,i,j,.inl q,r⟩
  · obtain ⟨i,j,r⟩ := well_leaf H l (.inr rfl) q
    exact .inl ⟨p,i,j,.inr q,r⟩
  · exact .inr (.inl ⟨p,q,well_neg H l q⟩)
  · exact .inr (.inr (.inl ⟨p,x,y,q,r,well_and H l q r⟩))
  exact .inr (.inr (.inr ⟨p,q,well_ex H l q⟩))

end OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
