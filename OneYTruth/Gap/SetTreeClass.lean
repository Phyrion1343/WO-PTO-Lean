import OneYTruth.Gap.SetTreeLevels
import OneYTruth.Gap.HistoryPlace

/-!
# The constructible class of the countable background

The class is definable over the second-order domain. It has the
same ordinals as the background and is closed under adjunction.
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

open Parse
variable {x y : Obj A}

theorem Stage.step (s : Stage i a d t)
    (l : Levels.Def (V A) (tests (V A)) b a d t) : Step (V A) a b := by
  refine ⟨s.trans,fun x _ m => extend_param s.truth l x.property m,?_⟩
  intro x y q m
  refine Fixed.comprehension s.truth l _ (update (fun _ => x) 9 y) ?_ m
  intro j _
  by_cases e : j = 8
  · exact .inr fun _ => by simp [twoEnv,singletonEnv,e]
  by_cases u : j = 9
  · exact .inr fun _ => by simp [twoEnv,u]
  exact .inl fun _ => by simp [twoEnv,singletonEnv,e,u]

theorem Stage.increase (s : Stage i a d t) (l : Stage j b v w)
    (m : mem i j ∨ i = j) (h : mem z a) : mem z b := by
  rcases m with m|rfl
  · exact (l.nested s m).2 _ h
  obtain ⟨rfl,_,_⟩ := s.unique l
  exact h

theorem Stage.common (s : Stage i a d t) (l : Stage j b v w)
    (p : mem x a) (q : mem y b) :
    ∃ k z u e, Stage k z u e ∧ mem x z ∧ mem y z ∧ (k = i ∨ k = j) := by
  rcases compare i j s.ord l.ord with m|e|m
  · exact ⟨_,_,_,_,l,(l.nested s m).2 _ p,q,.inr rfl⟩
  · exact ⟨_,_,_,_,l,s.increase l (.inr e) p,q,.inr rfl⟩
  exact ⟨_,_,_,_,s,p,(s.nested l m).2 _ q,.inl rfl⟩

def L (z : Obj A) := ∃ i a d t, Stage i a d t ∧ mem z a

theorem class_def : Property (@L _ W D A) := by
  intro X Γ z r
  refine exObj ?_
  intro Y Δ π m i e
  refine exObj ?_
  intro Z Θ ρ n a l
  refine exObj ?_
  intro T Λ τ w d k
  refine exObj ?_
  intro S Ξ σ h t u
  let o := w.trans h
  let b := n.trans o
  exact (stage_def (e.expr.comp b) (l.expr.comp o) (k.expr.comp h) u.expr).and
    ((r.comp (m.trans b)).mem (l.expr.comp o))

theorem Stage.inside (s : Stage i a d t) : L a := by
  obtain ⟨_,_,_,_,l,p,_⟩ := s.next
  exact ⟨_,_,_,_,l,(l.nested s p.1).1⟩

theorem Stage.member (s : Stage i a d t) (h : mem z a) : L z :=
  ⟨_,_,_,_,s,h⟩

theorem ord_L (o : Ord i) : L i := by
  obtain ⟨j,l,m⟩ := ordinal_next o
  obtain ⟨_,_,_,s⟩ := stage l
  exact s.member ((s.trace _).mp m.1).1

theorem omega_L (A : Arithmetic W D) : L (omega A) := ord_L (omega_ord _)

theorem L.down (h : L x) (k : mem y x) : L y := by
  obtain ⟨_,_,_,_,s,m⟩ := h
  exact s.member (s.trans _ m _ k)

theorem num_L (A : Arithmetic W D) (i : N) : L (num A i) :=
  (omega_L A).down ((numbers _ _).mpr ⟨_,rfl⟩)

theorem L.common (h : L x) (k : L y) :
    ∃ i a d t, Stage i a d t ∧ mem x a ∧ mem y a := by
  obtain ⟨_,_,_,_,s,p⟩ := h
  obtain ⟨_,_,_,_,l,q⟩ := k
  obtain ⟨_,_,_,_,r,u,v,_⟩ := s.common l p q
  exact ⟨_,_,_,_,r,u,v⟩

theorem L.add (h : L x) (k : L y) (p : Adjoin x y z) : L z := by
  obtain ⟨_,_,_,_,s,m,n⟩ := h.common k
  obtain ⟨_,_,_,_,l,_,u⟩ := s.next
  obtain ⟨g,w,e⟩ := (s.step u).add m n
  have a : g = z := ext fun j => (e j).trans (p j).symm
  exact a ▸ l.member w

theorem L.double (h : L x) (k : L y) : L (SetTree.double x y) := by
  obtain ⟨_,_,_,_,s,m,n⟩ := h.common k
  obtain ⟨_,_,_,_,l,_,u⟩ := s.next
  obtain ⟨g,w,e⟩ := (s.step u).double m n
  exact (double_iff.mp e) ▸ l.member w

theorem L.pair (h : L x) (k : L y) : L (SetTree.pair x y) :=
  (h.double h).double (h.double k)

theorem Stage.closed (s : Stage i a d t) (l : ¬∃ j, Levels.Before (V A) j i)
    (u : mem (tag₀ A) a) : Closed a := by
  refine ⟨s.trans,u,?_⟩
  intro x y m n
  obtain ⟨_,r,_,_,_,h,p⟩ := (s.limit l _).mp m
  obtain ⟨_,v,_,_,_,f,q⟩ := (s.limit l _).mp n
  obtain ⟨k,b,_,_,w,c,e,t⟩ := h.common f p q
  obtain ⟨j,z,_,_,o,a₀,g⟩ := w.next
  obtain ⟨g',m',p'⟩ := (w.step g).add c e
  have k₀ : mem k i := t.elim (fun eq => eq.symm ▸ r) (fun eq => eq.symm ▸ v)
  rcases compare j i o.ord s.ord with m|rfl|n
  · exact ⟨_,(s.nested o m).2 _ m',p'⟩
  · exact (l ⟨_,a₀⟩).elim
  rcases a₀.2 _ n with r|rfl
  · exact (irrefl _ (s.ord.1 _ k₀ _ r)).elim
  exact (irrefl _ k₀).elim

#print axioms class_def
#print axioms L.add

end Build

end OmegaY.PTO.Gap.SetTree
