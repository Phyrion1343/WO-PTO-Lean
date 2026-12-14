import OneYTruth.Gap.SetTreeCollect
import OneYTruth.Gap.HistoryScan

/-!
# Coherence of constructible histories in the countable background

The histories use the exact internal syntax, valuation and truth
tests of the thin theory. Simultaneous strong induction compares two
given histories without requiring their cutoff ordinals to agree.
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

theorem run_def (i : Expr Γ p) (g : Expr Γ q) (a : Expr Γ l) :
    Def A Γ (fun x => Runs (V A) (p x) (q x) (l x)) := by
  let σ (x : X) (j : ℕ) := if j = 0 then p x else if j = 1 then q x else l x
  have h (j) : Expr Γ (fun x => σ x j) := by
    unfold σ; split_ifs <;> first | exact i | exact g | exact a
  exact (matrix (Levels.Syntax.history_matrix checks) (fun _ _ => False) h).congr
    fun _ => Levels.history_real (checked (V A))

noncomputable def record (i a d t : Obj A) := pair i (pair a (pair d t))

theorem triple : Levels.Triple (V A) z i a d t ↔ z = record i a d t := by
  unfold Levels.Triple
  simp only [pair_iff,record]
  exact ⟨fun ⟨m,n,e,l,r⟩ => by rw [e,l,r],fun e => ⟨_,_,e,rfl,rfl⟩⟩

theorem row : Levels.Row (V A) g i a d t ↔ mem (record i a d t) g := by
  unfold Levels.Row
  simp only [triple,exists_eq_right]
  rfl

theorem row_def {b : X → Obj A} (g : Expr Γ b) (i : Expr Γ p)
    (a : Expr Γ q) (d : Expr Γ l) (t : Expr Γ o) :
    Def A Γ (fun x => Levels.Row (V A) (b x) (p x) (q x) (l x) (o x)) :=
  ((i.pair (a.pair (d.pair t))).mem g).congr fun _ => row.symm

theorem same_def (g k : Obj A) (i : Expr Γ p) :
    Def A Γ (fun x => Levels.History.Same (V A) g k (p x)) := by
  refine allObj ?_
  intro Y Δ π m a l
  refine allObj ?_
  intro Z Θ ρ n d r
  refine allObj ?_
  intro T Λ τ w t u
  let h := n.trans w
  let k₀ := i.comp (m.trans h)
  exact (row_def (Expr.const _ g) k₀ (l.expr.comp h) (r.expr.comp w) u.expr).iff
    (row_def (Expr.const _ k) k₀ (l.expr.comp h) (r.expr.comp w) u.expr)

theorem next (h : Runs (V A) c g z) (r : Runs (V A) e k u)
    (x : Levels.Row (V A) g i a d t) (y : Levels.Row (V A) k i b v w)
    (past : ∀ j, mem j i → Levels.History.Same (V A) g k j) :
    a = b ∧ d = v ∧ t = w := by
  obtain ⟨m,_,p,va,l,s⟩ := h.2.2.2.1 _ _ _ _ x
  obtain ⟨_,_,q,vb,l',s'⟩ := r.2.2.2.1 _ _ _ _ y
  have ab : a = b := by
    by_cases n : Levels.Vacant (V A) i
    · exact ext fun _ => iff_of_false (va n _) (vb n _)
    by_cases t : ∃ j, Levels.Before (V A) j i
    · obtain ⟨j,t⟩ := t
      obtain ⟨a₀,d₀,t₀,p⟩ := h.2.2.1 _ (.inl (m.down h.1 t.1))
      exact def_unique (s _ t _ _ _ p) (s' _ t _ _ _ ((past _ t.1 _ _ _).mp p))
    apply ext
    intro x
    change Mem (V A) x a ↔ Mem (V A) x b
    rw [l ⟨n,t⟩ x,l' ⟨n,t⟩ x]
    constructor
    · rintro ⟨j,m,a,d,t,r,w⟩
      exact ⟨j,m,a,d,t,(past _ m _ _ _).mp r,w⟩
    rintro ⟨j,m,a,d,t,r,w⟩
    exact ⟨j,m,a,d,t,(past _ m _ _ _).mpr r,w⟩
  subst b
  exact ⟨rfl,unique_truth p q⟩

theorem coherent (h : Runs (V A) c g z) (r : Runs (V A) e k u)
    (i : Obj A) (l : Levels.Through (V A) c i) (m : Levels.Through (V A) e i) :
    Levels.History.Same (V A) g k i := by
  let P (x : Obj A) := Levels.Through (V A) c x → Levels.Through (V A) e x →
    Levels.History.Same (V A) g k x
  have d : Property P := by
    intro X Γ x l
    have t (a : Obj A) := (l.mem (Expr.const _ a)).or (l.eq (Expr.const _ a))
    exact (t c).imp ((t e).imp (same_def g k l))
  refine Property.induct (P := P) d ?_ i l m
  intro x prev a b
  have past (y) (n : mem y x) := prev y n (.inl (a.down h.1 n)) (.inl (b.down r.1 n))
  intro f d t
  constructor
  · intro p
    obtain ⟨_,_,_,q⟩ := r.2.2.1 x b
    obtain ⟨rfl,rfl,rfl⟩ := next h r p q past
    exact q
  intro q
  obtain ⟨_,_,_,p⟩ := h.2.2.1 x a
  obtain ⟨rfl,rfl,rfl⟩ := next h r p q past
  exact p

def Stage (i a d t : Obj A) := ∃ c g z,
  Runs (V A) c g z ∧ Levels.Row (V A) g i a d t

theorem stage_def (i : Expr Γ p) (a : Expr Γ q) (d : Expr Γ l) (t : Expr Γ o) :
    Def A Γ (fun x => Stage (p x) (q x) (l x) (o x)) := by
  refine exObj ?_
  intro Y Δ π m c b
  refine exObj ?_
  intro Z Θ ρ n g k
  refine exObj ?_
  intro T Λ τ w z u
  let h := n.trans w
  let r := m.trans h
  exact (run_def (b.expr.comp h) (k.expr.comp w) u.expr).and
    (row_def (k.expr.comp w) (i.comp r) (a.comp r) (d.comp r) (t.comp r))

theorem Stage.unique (l : Stage i a d t) (r : Stage i b v w) :
    a = b ∧ d = v ∧ t = w := by
  obtain ⟨c,g,z,h,p⟩ := l
  obtain ⟨e,k,u,s,q⟩ := r
  let a₀ := h.2.2.2.1 _ _ _ _ p
  let b₀ := s.2.2.2.1 _ _ _ _ q
  exact b₀.2.1 _ _ _ ((coherent h s _ a₀.1 b₀.1 _ _ _).mp p)

theorem Stage.ord (l : Stage i a d t) : Head.Ord (V A) i := by
  obtain ⟨_,_,_,h,p⟩ := l
  exact (h.2.2.2.1 _ _ _ _ p).1.ord h.1

theorem Stage.truth (l : Stage i a d t) : RowTest (V A) a d t := by
  obtain ⟨_,_,_,h,p⟩ := l
  exact (h.2.2.2.1 _ _ _ _ p).2.2.1

theorem Stage.down (l : Stage i a d t) (m : mem j i) : ∃ x y z, Stage j x y z := by
  obtain ⟨c,g,z,h,p⟩ := l
  obtain ⟨x,y,t,r⟩ := h.2.2.1 _ (.inl ((h.2.2.2.1 _ _ _ _ p).1.down h.1 m))
  exact ⟨x,y,t,c,g,z,h,r⟩

theorem Stage.successor (l : Stage i a d t) (m : Levels.Before (V A) j i)
    (k : Stage j b v w) : Levels.Def (V A) (tests (V A)) a b v w := by
  obtain ⟨c,g,z,h,p⟩ := l
  obtain ⟨x,y,t,r⟩ := h.2.2.1 _ (.inl ((h.2.2.2.1 _ _ _ _ p).1.down h.1 m.1))
  obtain ⟨rfl,rfl,rfl⟩ := k.unique ⟨c,g,z,h,r⟩
  exact (h.2.2.2.1 _ _ _ _ p).2.2.2.2.2 _ m _ _ _ r

theorem Stage.limit (l : Stage i a d t) (p : ¬∃ j, Levels.Before (V A) j i) (x : Obj A) :
    mem x a ↔ ∃ j, mem j i ∧ ∃ b v w, Stage j b v w ∧ mem x b := by
  obtain ⟨c,g,z,h,r⟩ := l
  obtain ⟨m,_,_,vac,lim,_⟩ := h.2.2.2.1 _ _ _ _ r
  by_cases e : Levels.Vacant (V A) i
  · exact iff_of_false (vac e x) (fun ⟨_,l,_⟩ => e _ l)
  refine (lim ⟨e,p⟩ x).trans ?_
  refine ⟨fun ⟨j,u,b,v,w,t,k⟩ => ⟨j,u,b,v,w,⟨c,g,z,h,t⟩,k⟩,?_⟩
  rintro ⟨j,u,b,v,w,t,k⟩
  obtain ⟨a,d,s,q⟩ := h.2.2.1 _ (.inl (m.down h.1 u))
  obtain ⟨rfl,rfl,rfl⟩ := t.unique ⟨c,g,z,h,q⟩
  exact ⟨_,u,_,_,_,q,k⟩

#print axioms Stage.unique
#print axioms Stage.limit

end Build

end OmegaY.PTO.Gap.SetTree
