import OneYTruth.Gap.NameSpace

/-!
# Bounded rank recursion in the quotient

A strictly increasing map into the source addresses is used to
schedule the collapses. It need not already be an internal graph or
hit every address. Extra gaps in its image are harmless.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
open SetRank
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {x y w r f p g t z : W}

structure Rating (C : Coding H T) (k : ℕ) (w r : W) where
  atIndex : W → Index H k → Prop
  bound : Index H k
  total : ∀ x, Mem T x w → ∃ i, i < bound ∧ atIndex x i
  less : ∀ {x y i j}, Mem T x w → Mem T y w → Graph.Entry T r x y →
    atIndex x i → atIndex y j → i < j
  read : ∀ {X : Type} {Γ : Set (X → U)} (x : X → W) (i : X → Index H k),
    C.Computed Γ x → Input H Γ i → Def V Γ (fun z => atIndex (x z) (i z))

namespace Coding.Computed

theorem rankGood (w r : W) {f : X → W} (p : C.Computed Γ f) :
    Def V Γ (fun x => Good T w r (f x)) := by
  let σ := fun x (i : ℕ) => if i = 6 then w else if i = 7 then r else f x
  have h (i : ℕ) : C.Computed Γ (fun x => σ x i) := by
    by_cases a : i = 6
    · subst i; exact const C _
    by_cases b : i = 7
    · subst i; exact const C _
    simp only [σ,if_neg a,if_neg b]
    exact p
  exact (pure (good_matrix 12) σ h).congr fun _ => good_real

theorem supported (w r : W) {f u v : X → W} (p : C.Computed Γ f)
    (a : C.Computed Γ u) (b : C.Computed Γ v) :
    Def V Γ (fun x => Scan.Supported T (f x) w r (u x) (v x)) := by
  have n := new C Γ
  exact ex (C := C) (P := fun x g => Mem T g (f x) ∧ Good T w r g ∧
    Graph.Entry T g (u x) (v x))
    ((n.mem (p.fst _)).and ((n.rankGood w r).and (n.entry (a.fst _) (b.fst _))))

theorem value (w r : W) {u v : X → W} (a : C.Computed Γ u) (b : C.Computed Γ v) :
    Def V Γ (fun x => Value T w r (u x) (v x)) := by
  have n := new C Γ
  exact ex (C := C) (P := fun x g => Good T w r g ∧ Graph.Entry T g (u x) (v x))
    ((n.rankGood w r).and (n.entry (a.fst _) (b.fst _)))

end Coding.Computed
namespace Rating
variable (R : Rating C k w r)
include R

theorem min {Q : W → Prop} (d : C.Unary Q)
    (non : ∃ x, Mem T x w ∧ Q x) :
    ∃ x, Mem T x w ∧ Q x ∧ ∀ y, Mem T y w → Graph.Entry T r y x → ¬ Q y := by
  let b := fun i => ∃ x, Mem T x w ∧ Q x ∧ R.atIndex x i
  have h : Readable H k b := by
    intro Y Δ i a t
    have u : Input H Δ i := ⟨a,t⟩
    have n := Coding.Computed.new C Δ
    exact Coding.Computed.ex (C := C) (P := fun y x => Mem T x w ∧ Q x ∧ R.atIndex x (i y))
      ((n.mem (.const C _)).and ((d.comp (a := Prod.snd) (Term.snd _ _)).and
        (R.read _ _ n (u.fst _))))
  obtain ⟨x,m,q⟩ := non
  obtain ⟨i,_,a⟩ := R.total _ m
  obtain ⟨j,⟨y,l,t,b⟩,s⟩ := least_address h ⟨i,x,m,q,a⟩
  refine ⟨y,l,t,?_⟩
  intro z p e v
  obtain ⟨k,_,u⟩ := R.total _ p
  exact s k (R.less p l e u b) ⟨z,p,v,u⟩

theorem unique (G : HeadData T) (v : Value T w r x y) (u : Value T w r x z) : y = z := by
  let Q := fun x => ∃ y z, Value T w r x y ∧ Value T w r x z ∧ y ≠ z
  have d : C.Unary Q := by
    refine Coding.Unary.old ?_
    intro Y Δ f h
    refine Coding.Computed.ex (C := C) (P := fun t y => ∃ z, Value T w r (f t) y ∧
      Value T w r (f t) z ∧ y ≠ z) ?_
    refine Coding.Computed.ex (C := C) (P := fun (a : Y × Old V) z => Value T w r (f a.1) (C.read a.2) ∧
      Value T w r (f a.1) z ∧ C.read a.2 ≠ z) ?_
    let old := fun s : Old V => s.val
    let x := (h.fst old).fst old
    let y := (Coding.Computed.new C Δ).fst old
    let z := Coding.Computed.new C (up Δ old)
    exact (x.value w r y).and ((x.value w r z).and (y.eq z).neg)
  by_contra n
  obtain ⟨i,_,⟨a,b,⟨f,p,c⟩,⟨g,q,e⟩,bad⟩,s⟩ := R.min d ⟨_,v.mem,y,z,v,u,n⟩
  obtain ⟨_,l,m⟩ := p _ _ c
  obtain ⟨_,t,h⟩ := q _ _ e
  apply bad
  apply Canonical.ext G
  intro j
  rw [m,h]
  constructor
  · rintro ⟨k,d,r,b⟩
    obtain ⟨w,a⟩ := t _ d r
    have u : j = w := by
      by_contra n
      exact s _ d r ⟨j,w,⟨f,p,b⟩,⟨g,q,a⟩,n⟩
    exact ⟨k,d,r,u.symm ▸ a⟩
  rintro ⟨k,d,r,b⟩
  obtain ⟨w,a⟩ := l _ d r
  have u : j = w := by
    by_contra n
    exact s _ d r ⟨j,w,⟨g,q,b⟩,⟨f,p,a⟩,n⟩
  exact ⟨k,d,r,u.symm ▸ a⟩

theorem pred (G : HeadData T) (v : Value T w r x y) :
    ∀ z, Mem T z y ↔ ∃ u, Mem T u w ∧ Graph.Entry T r u x ∧ Value T w r u z := by
  obtain ⟨f,t,h⟩ := v
  obtain ⟨_,l,m⟩ := t _ _ h
  intro z
  rw [m]
  constructor
  · rintro ⟨u,a,b,c⟩
    exact ⟨u,a,b,f,t,c⟩
  rintro ⟨u,a,b,c⟩
  obtain ⟨v,d⟩ := l _ a b
  exact ⟨u,a,b,R.unique G ⟨f,t,d⟩ c ▸ d⟩

theorem clean (G : HeadData T) (s : Scan.Read T p w r g) : Good T w r g := by
  intro x y h
  obtain ⟨f,m,a,b⟩ := (s.graph _ _).mp h
  obtain ⟨v,l,u⟩ := a x y b
  refine ⟨v,fun j hj e => ?_,fun z => ?_⟩
  · obtain ⟨y',t⟩ := l j hj e
    exact ⟨_,(s.graph _ _).mpr ⟨f,m,a,t⟩⟩
  rw [u]
  constructor
  · rintro ⟨i,v,p,b⟩
    exact ⟨i,v,p,(s.graph _ _).mpr ⟨f,m,a,b⟩⟩
  rintro ⟨i,v,p,b⟩
  obtain ⟨j,hj⟩ := l _ v p
  obtain ⟨k,_,q,t⟩ := (s.graph _ _).mp b
  exact ⟨i,v,p,R.unique G ⟨f,a,hj⟩ ⟨k,q,t⟩ ▸ hj⟩

#print axioms clean
end Rating
end OmegaY.PTO.Gap.Thin.HeadClock
