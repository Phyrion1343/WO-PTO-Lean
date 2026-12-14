import OneYTruth.Gap.SetTreeRec

/-!
# Full truth over any set of the background

Work directly with the internal parse tests, using strict downward
recursion on the formula object. Recursion is simultaneous in every
valuation, so that quantification can append arbitrary elements.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth
variable {a b d f n t s v : Obj A} {p q l o : X → Obj A}

theorem admissible_def (d : Obj A) (f : Expr Γ p) (v : Expr Γ q) (n : Expr Γ l) :
    Def A Γ (fun x => Admissible (V A) d (p x) (q x) (l x)) := by
  let σ (x : X) (i : ℕ) :=
    if i = 5 then d else if i = 7 then p x else if i = 8 then q x else l x
  have h (i) : Expr Γ (fun x => σ x i) := by
    unfold σ; split_ifs <;> first | exact Expr.const _ d | exact f | exact v | exact n
  exact (matrix admissible_matrix (fun _ _ => False) h).congr fun _ => admissible_real

theorem eval_def (a d : Obj A) (t : Expr Γ p) (f : Expr Γ q) (v : Expr Γ l) (n : Expr Γ o) :
    Def A Γ (fun x => Eval (V A) a d (p x) (q x) (l x) (o x)) := by
  let σ (x : X) (i : ℕ) :=
    if i = 4 then a else if i = 5 then d else if i = 6 then p x else
      if i = 7 then q x else if i = 8 then l x else o x
  have h (i) : Expr Γ (fun x => σ x i) := by
    unfold σ
    split_ifs <;> first | exact Expr.const _ a | exact Expr.const _ d | exact t | exact f | exact v | exact n
  exact (matrix clause_matrix (fun _ _ => False) h).congr fun _ => clause_real

theorem eval_transfer
    (h : ∀ z, Below z f → ∀ y, Graph.Entry (V A) t z y ↔ Graph.Entry (V A) s z y)
    (e : Eval (V A) a d t f v n) : Eval (V A) a d s f v n := by
  obtain ⟨p,l⟩ := e
  refine ⟨p,?_⟩
  rcases l with l|l|⟨k,u⟩|⟨k,q,r,u,w,b⟩|⟨k,x,y,m,u,b,c⟩
  · exact .inl l
  · exact .inr (.inl l)
  · exact .inr (.inr (.inl ⟨k,mt (h _ (payload k) _).mpr u⟩))
  · exact .inr (.inr (.inr (.inl ⟨k,q,r,u,
      (h _ ((pair_down u).1.trans (payload k)) _).mp w,
      (h _ ((pair_down u).2.trans (payload k)) _).mp b⟩)))
  exact .inr (.inr (.inr (.inr ⟨k,x,y,m,u,b,(h _ (payload k) _).mp c⟩)))

def tarski (a d b : Obj A) (w : mem (omega A) b) (c : Closed b) : Rule A where
  apply t f v := ∃ n, Admissible (V A) d f v n ∧ Eval (V A) a d t f v n
  definable := by
    intro X Γ t f v s k h
    refine exObj ?_
    intro Y Δ π m n l
    exact (admissible_def d (k.comp m) (h.comp m) l.expr).and
      (eval_def a d (s.comp m) (k.comp m) (h.comp m) l.expr)
  support := b
  values := d
  bounded := by
    rintro t f v ⟨n,⟨l,_,g⟩,_⟩
    exact ⟨c.formula w g,l⟩
  locality := by
    intro t s f k v
    exact exists_congr fun _ => and_congr Iff.rfl
      ⟨eval_transfer k,eval_transfer (fun _ l _ => (k _ l _).symm)⟩

theorem same_length {m : Obj A} (p : Graph.OnDomain (V A) v n) (q : Graph.OnDomain (V A) v m) :
    n = m := by
  apply ext
  intro z
  exact ⟨fun l => by obtain ⟨_,e,_⟩ := p.2 _ l; exact q.domain e,
    fun l => by obtain ⟨_,e,_⟩ := q.2 _ l; exact p.domain e⟩

theorem truth (a : Obj A) : ∃ d t, RowTest (V A) a d t := by
  obtain ⟨b,w,c⟩ := closed (omega A)
  obtain ⟨d,r⟩ := domain a
  obtain ⟨t,k,h⟩ := (tarski a d b w c).solve
  refine ⟨d,t,r,?_,?_⟩
  · intro z l
    obtain ⟨f,v,_,p⟩ := k _ l
    obtain ⟨n,u,_⟩ := (h f v).mp ⟨z,l,p⟩
    exact ⟨f,v,n,p,u⟩
  intro f v n m
  refine (h _ _).trans ⟨?_,fun e => ⟨n,m,e⟩⟩
  rintro ⟨i,u,e⟩
  obtain rfl := same_length m.2.1 u.2.1
  exact e

theorem unique_truth {d' : Obj A} (p : RowTest (V A) a d t) (q : RowTest (V A) a d' s) :
    d = d' ∧ t = s := by
  have e : d = d' := ext fun z => (p.1.1 z).trans (q.1.1 z).symm
  subst d'
  obtain ⟨b,w,c⟩ := closed (omega A)
  let R := tarski a d b w c
  have l (t : Obj A) (p : RowTest (V A) a d t) (f v : Obj A) :
      Graph.Entry (V A) t f v ↔ R.apply t f v := by
    constructor
    · rintro ⟨z,k,u⟩
      obtain ⟨f',v',n,j,m⟩ := p.2.1 _ k
      obtain ⟨rfl,rfl⟩ := j.injective u
      exact ⟨n,m,(p.2.2 _ _ _ m).mp ⟨z,k,u⟩⟩
    rintro ⟨n,m,h⟩
    exact (p.2.2 _ _ _ m).mpr h
  have h (f v) : Graph.Entry (V A) t f v ↔ Graph.Entry (V A) s f v :=
    R.agree (i := f) (j := f) (t := t) (s := s) (fun x _ => l _ p x)
      (fun x _ => l _ q x) f (.inr rfl) (.inr rfl) v
  refine ⟨rfl,ext fun z => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨f,v,n,u,_⟩ := p.2.1 _ m
    rw [pair_iff.mp u]
    exact entry_iff.mp ((h _ _).mp ⟨z,m,u⟩)
  intro m
  obtain ⟨f,v,n,u,_⟩ := q.2.1 _ m
  rw [pair_iff.mp u]
  exact entry_iff.mp ((h _ _).mpr ⟨z,m,u⟩)

#print axioms truth
#print axioms unique_truth

end OmegaY.PTO.Gap.SetTree
