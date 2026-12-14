import OneYTruth.Gap.OldDepth

/-! Evaluation of arbitrary old formula codes on words of names.
The recursion reads a table at smaller internal depths. The resulting
equations on formulas no longer mention a depth counter. -/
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

def Atom (H : HeadData V) (g p : Old V) (E : Symbol H k → Symbol H k → Prop) :=
  ∃ a b, Graph.Pair (part V) p (pos H a) (pos H b) ∧
    ∃ s t, Read H g a s ∧ Read H g b t ∧ E s t

def Clause (H : HeadData V) (i : Index H k) (n : Num V) (f g : Old V)
    (E M : Symbol H k → Symbol H k → Prop) (S : Num V → Old V → Old V → Prop) :=
  ∃ p, (Node (part V) f (pos H n) 0 p ∧ Atom H g p E) ∨
    (Node (part V) f (pos H n) 1 p ∧ Atom H g p M) ∨
    (Node (part V) f (pos H n) 2 p ∧ ¬S n p g) ∨
    (Node (part V) f (pos H n) 3 p ∧ ∃ x y, Graph.Pair (part V) p x y ∧ S n x g ∧ S n y g) ∨
    (Node (part V) f (pos H n) 4 p ∧ ∃ s : Symbol H k, s.1 < i ∧
      ∃ q, Push H g n s q ∧ S (bump H n) p q)

def EvalBody (H : HeadData V) (i : Index H k) (n d : Num V) (f g : Old V)
    (E M : Symbol H k → Symbol H k → Prop) (prev : Num V → Num V → Old V → Old V → Prop) :=
  Depth H n f d ∧ ListOf H i n g ∧ Clause H i n f g E M (fun m p q => ∃ e, prev m e p q)

def Sat (H : HeadData V) (_i : Index H k) (R : Num V → Num V → Old V → Old V → Prop)
    (n : Num V) (f g : Old V) := ∃ d, R n d f g

def Computes (H : HeadData V) (i : Index H k)
    (E M : Symbol H k → Symbol H k → Prop) (R : Num V → Num V → Old V → Old V → Prop) :=
  ∀ n d f g, R n d f g ↔ EvalBody H i n d f g E M
    (fun m e p q => cast H e < cast H d ∧ R m e p q)

theorem Clause.move (a : Clause H i n f g E M S)
    (h : ∀ m p q, Child (part V) f p → (S m p q ↔ T m p q)) : Clause H i n f g E M T := by
  obtain ⟨p,e⟩ := a
  refine ⟨p,?_⟩
  rcases e with e|e|⟨l,v⟩|⟨l,x,y,t,u,v⟩|⟨l,s,b,q,t,u⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl ⟨l,mt (h _ _ _ (child_neg l)).mpr v⟩))
  · exact .inr (.inr (.inr (.inl ⟨l,x,y,t,
      (h _ _ _ (child_left l t)).mp u,(h _ _ _ (child_right l t)).mp v⟩)))
  exact .inr (.inr (.inr (.inr ⟨l,s,b,q,t,(h _ _ _ (child_ex l)).mp u⟩)))

theorem Clause.congr (h : ∀ m p q, Child (part V) f p → (S m p q ↔ T m p q)) :
    Clause H i n f g E M S ↔ Clause H i n f g E M T :=
  ⟨fun a => a.move h,fun a => a.move (fun m p q t => (h m p q t).symm)⟩

namespace Computes

theorem valid (c : Computes H i E M R) (v : R n d f g) :
    Depth H n f d ∧ ListOf H i n g :=
  ⟨((c _ _ _ _).mp v).1,((c _ _ _ _).mp v).2.1⟩

theorem admits (c : Computes H i E M R) (h : Sat H i R n f g) :
    Well (part V) f (pos H n) ∧ ListOf H i n g := by
  obtain ⟨d,v⟩ := h
  exact ⟨(c.valid v).1.1,(c.valid v).2⟩

theorem at_depth (c : Computes H i E M R) :
    R n d f g ↔ Depth H n f d ∧ ListOf H i n g ∧ Clause H i n f g E M (Sat H i R) := by
  rw [c, EvalBody]
  apply and_congr_right
  intro a
  apply and_congr Iff.rfl
  apply Clause.congr
  intro m p q child
  exact ⟨fun ⟨e,_,v⟩ => ⟨e,v⟩,fun ⟨e,v⟩ => ⟨e,a.earlier child (c.valid v).1,v⟩⟩

theorem eqn (c : Computes H i E M R) :
    Sat H i R n f g ↔ Well (part V) f (pos H n) ∧ ListOf H i n g ∧
      Clause H i n f g E M (Sat H i R) := by
  constructor
  · rintro ⟨d,v⟩
    exact ⟨(c.valid v).1.1,(c.at_depth.mp v).2⟩
  rintro ⟨w,l,v⟩
  obtain ⟨d,a⟩ := depth_exists H w
  exact ⟨d,c.at_depth.mpr ⟨a,l,v⟩⟩

theorem eval (c : Computes H i E M R) (w : Well (part V) f (pos H n)) (l : ListOf H i n g) :
    Sat H i R n f g ↔ Clause H i n f g E M (Sat H i R) :=
  c.eqn.trans ⟨fun h => h.2.2,fun t => ⟨w,l,t⟩⟩

theorem at_only (c : Computes H i E M R) (d' : Depth H n f d) :
    R n d f g ↔ Sat H i R n f g := by
  refine ⟨fun v => ⟨d,v⟩,?_⟩
  rintro ⟨e,v⟩
  exact (c.valid v).1.unique d' ▸ v

end Computes

#print axioms Computes.eqn
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
