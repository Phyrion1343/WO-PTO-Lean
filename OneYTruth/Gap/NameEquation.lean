import OneYTruth.Gap.NameEval

/-! Individual truth equations for evaluating names. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function OldSyntax NameCode
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {i : Index H k} {n m d : Num V} {f g p q x y : Old V}
    {E M : Symbol H k → Symbol H k → Prop}
    {R : Num V → Num V → Old V → Old V → Prop}
    {S T : Num V → Old V → Old V → Prop}
    {s t : Symbol H k}

def Test (H : HeadData V) (i : Index H k) (n : Num V) (g p : Old V)
    (E M : Symbol H k → Symbol H k → Prop) (S : Num V → Old V → Old V → Prop) :
    ℕ → Prop
  | 0 => Atom H g p E
  | 1 => Atom H g p M
  | 2 => ¬S n p g
  | 3 => ∃ x y, Graph.Pair (part V) p x y ∧ S n x g ∧ S n y g
  | 4 => ∃ s : Symbol H k, s.1 < i ∧ ∃ q, Push H g n s q ∧ S (bump H n) p q
  | _ => False

theorem Clause.test {u : ℕ} (h : Node (part V) f (pos H n) u p) :
    Clause H i n f g E M S ↔ Test H i n g p E M S u := by
  constructor
  · rintro ⟨q,⟨z,v⟩|⟨z,v⟩|⟨z,v⟩|⟨z,v⟩|⟨z,v⟩⟩ <;>
      obtain ⟨rfl,rfl⟩ := (same H h z).2 <;> exact v
  intro v
  refine ⟨p,?_⟩
  match u with
  | 0 => exact .inl ⟨h,v⟩
  | 1 => exact .inr (.inl ⟨h,v⟩)
  | 2 => exact .inr (.inr (.inl ⟨h,v⟩))
  | 3 => exact .inr (.inr (.inr (.inl ⟨h,v⟩)))
  | 4 => exact .inr (.inr (.inr (.inr ⟨h,v⟩)))
  | _+5 => exact False.elim v

theorem Atom.values {a b : Num V} (l : ListOf H i n g)
    (r : Graph.Pair (part V) p (pos H a) (pos H b))
    (u : Read H g a s) (v : Read H g b t) : Atom H g p E ↔ E s t := by
  constructor
  · rintro ⟨a',b',r',s',t',u',v',w⟩
    obtain ⟨h,e⟩ := r.injective r'
    obtain rfl := pos_inj h
    obtain rfl := pos_inj e
    obtain rfl := l.unique u u'
    obtain rfl := l.unique v v'
    exact w
  exact fun w => ⟨a,b,r,s,t,u,v,w⟩

namespace Computes

theorem test (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    {u : ℕ} (h : Node (part V) f (pos H n) u p) :
    Sat H i R n f g ↔ Test H i n g p E M (Sat H i R) u :=
  (c.eval w l).trans (Clause.test h)

theorem equal (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    (h : Node (part V) f (pos H n) 0 p) {a b : Num V}
    (r : Graph.Pair (part V) p (pos H a) (pos H b)) (u : Read H g a s) (v : Read H g b t) :
    Sat H i R n f g ↔ E s t :=
  (c.test w l h).trans (Atom.values l r u v)

theorem member (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    (h : Node (part V) f (pos H n) 1 p) {a b : Num V}
    (r : Graph.Pair (part V) p (pos H a) (pos H b)) (u : Read H g a s) (v : Read H g b t) :
    Sat H i R n f g ↔ M s t :=
  (c.test w l h).trans (Atom.values l r u v)

theorem neg (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    (h : Node (part V) f (pos H n) 2 p) :
    Sat H i R n f g ↔ ¬Sat H i R n p g := c.test w l h

theorem both (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    (h : Node (part V) f (pos H n) 3 p) (r : Graph.Pair (part V) p x y) :
    Sat H i R n f g ↔ Sat H i R n x g ∧ Sat H i R n y g := by
  refine (c.test w l h).trans ?_
  constructor
  · rintro ⟨a,b,r',u⟩
    obtain ⟨rfl,rfl⟩ := r.injective r'
    exact u
  exact fun z => ⟨_,_,r,z⟩

theorem ex (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g)
    (h : Node (part V) f (pos H n) 4 p) :
    Sat H i R n f g ↔ ∃ s : Symbol H k, s.1 < i ∧
      ∃ q, Push H g n s q ∧ Sat H i R (bump H n) p q := c.test w l h

end Computes

#print axioms Computes.ex
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
