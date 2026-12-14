import OneYTruth.Gap.SetTreeTruth

/-!
# A set of definable subsets of an arbitrary set

A family of subsets indexed by one countable set is a set, even if
the arithmetic model lacks a countable choice scheme. Each member is
represented on the same support. The index for a definable subset is
the ordered pair of its formula and its parameter tuple.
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

theorem powers {P : Obj A → Obj A → Prop} (d : Relation P) (a b : Obj A) :
    ∃ t, ∀ z, mem z t ↔ ∃ i, mem i b ∧ ∀ u, mem u z ↔ mem u a ∧ P i u := by
  obtain ⟨g,w,h⟩ := common a b
  let Q (u i : N) := mem (node g u) a ∧ P (node g i) (node g u)
  have k : Family A Q := by
    intro X Γ u i l s
    let x := (node_def Γ g u l).expr
    let y := (node_def Γ g i s).expr
    exact (x.mem (Expr.const _ a)).and (d y x)
  obtain ⟨c,e⟩ := enlarge g k
  let r (i) := A.raw.pair (A.raw.S A.raw.zero) i
  have l : Def A (single D) (fun x => ∃ i, r i = x ∧ mem (node g i) b) := by
    refine exN ?_
    intro Y Δ π m i s
    exact (Def.pair A (Term.const _) s (m.num (arg D))).and
      ((node_def _ g _ s).expr.mem (Expr.const _ b))
  obtain ⟨t,u⟩ := box c l.close
  have eq (i y) : mem y (node c (r i)) ↔ mem y a ∧ P (node g i) y := by
    refine (e.2 i y).trans ⟨?_,?_⟩
    · rintro ⟨j,q,rfl⟩
      exact q
    rintro ⟨p,q⟩
    obtain ⟨j,rfl⟩ := w _ p
    exact ⟨_,⟨p,q⟩,rfl⟩
  refine ⟨t,fun z => (u z).trans ⟨?_,?_⟩⟩
  · rintro ⟨j,⟨i,rfl,v⟩,rfl⟩
    exact ⟨_,v,eq i⟩
  rintro ⟨z,m,p⟩
  obtain ⟨j,rfl⟩ := h _ m
  exact ⟨_,⟨j,rfl,m⟩,ext fun y => (eq j y).trans (p y).symm⟩

theorem legal_def (a d : Obj A) (f : Expr Γ p) (v : Expr Γ q) :
    Def A Γ (fun x => Levels.Legal (V A) (tests (V A)) a d (p x) (q x)) := by
  let σ (x : X) (i : ℕ) :=
    if i = 8 then a else if i = 9 then d else if i = 12 then p x else q x
  have h (i) : Expr Γ (fun x => σ x i) := by
    unfold σ; split_ifs <;> first | exact Expr.const _ a | exact Expr.const _ d | exact f | exact v
  have sm : Matrix false (Levels.legal checks) := .both (.mem _ _) params_matrix
  exact (matrix sm (fun _ _ => False) h).congr fun _ =>
    (checked (V A)).legal_real

theorem val_append (f : Expr Γ p) (v : Expr Γ q) (z : Expr Γ l) :
    Def A Γ (fun x => Val.Append (V A) (p x) (q x) (l x)) := by
  let σ (x : X) (i : ℕ) := if i = 0 then p x else if i = 1 then q x else l x
  have h (i) : Expr Γ (fun x => σ x i) := by
    unfold σ; split_ifs <;> first | exact f | exact v | exact z
  exact (matrix (Val.append_matrix 0 1 2) (fun _ _ => False) h).congr fun _ =>
    Val.append_real 0 1 2

def Answer (d t z x : Obj A) := ∃ f p, z = pair f p ∧ ∃ v,
  mem v d ∧ Val.Append (V A) p x v ∧ Graph.Entry (V A) t f v

theorem answer (d t : Obj A) : Relation (Answer d t) := by
  intro X Γ z x a b
  refine exObj ?_
  intro Y Δ π m f l
  refine exObj ?_
  intro Z Θ ρ n p k
  let u := m.trans n
  refine ((a.comp u).eq ((l.expr.comp n).pair k.expr)).and (exObj ?_)
  intro T Λ τ v w q
  exact (q.expr.mem (Expr.const _ _)).and
    ((val_append (k.expr.comp v) (b.comp (u.trans v)) q.expr).and
      ((Expr.const _ t).entry (l.expr.comp (n.trans v)) q.expr))

theorem answer_pair (d t f p x : Obj A) :
    Answer d t (pair f p) x ↔ ∃ v,
      mem v d ∧ Val.Append (V A) p x v ∧ Graph.Entry (V A) t f v := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨i,j,l,e⟩
  obtain ⟨rfl,rfl⟩ := (pair_iff.mpr l).injective (pair_iff.mpr rfl)
  exact e

theorem legal_set (a d : Obj A) :
    ∃ y : Obj A, ∀ z, mem z y ↔
      ∃ f p, Levels.Legal (V A) (tests (V A)) a d f p ∧ z = pair f p := by
  obtain ⟨b,m,c⟩ := closed (omega A)
  obtain ⟨y,h,_⟩ := relation
    (P := Levels.Legal (V A) (tests (V A)) a d)
    (fun l r => legal_def a d l r) (x := b) (y := d) (by
      rintro f p ⟨k,_,_,_,_,w⟩
      exact ⟨c.formula m w,k⟩)
  exact ⟨y,h⟩

theorem def_level (a d t : Obj A) : ∃ b, Levels.Def (V A) (tests (V A)) b a d t := by
  obtain ⟨y,h⟩ := legal_set a d
  obtain ⟨b,k⟩ := powers (P := Answer d t) (answer d t) a y
  refine ⟨b,fun x m => ?_,fun f p q => ?_⟩
  · obtain ⟨z,l,r⟩ := (k _).mp m
    obtain ⟨f,p,u,rfl⟩ := (h z).mp l
    exact ⟨f,p,u,fun w => (r w).trans (and_congr Iff.rfl (answer_pair _ _ _ _ _))⟩
  have d₀ : Property (Answer d t (pair f p)) :=
    fun a => answer d t (Expr.const _ _) a
  obtain ⟨x,r⟩ := d₀.separate a
  exact ⟨x,(k _).mpr ⟨_,(h _).mpr ⟨f,p,q,rfl⟩,r⟩,
    fun w => (r w).trans (and_congr Iff.rfl (answer_pair _ _ _ _ _))⟩

theorem def_unique {u : Obj A} (p : Levels.Def (V A) (tests (V A)) b a d t)
    (q : Levels.Def (V A) (tests (V A)) u a d t) : b = u := by
  have sub {b u : Obj A} (p : Levels.Def (V A) (tests (V A)) b a d t)
      (q : Levels.Def (V A) (tests (V A)) u a d t) (x : Obj A) (m : mem x b) :
      mem x u := by
    obtain ⟨f,p,l,e⟩ := p.1 _ m
    obtain ⟨y,k,h⟩ := q.2 _ _ l
    have eq : x = y := ext fun z => (e z).trans (h z).symm
    exact eq.symm ▸ k
  exact ext fun z => ⟨sub p q z,sub q p z⟩

#print axioms def_level

end OmegaY.PTO.Gap.SetTree
