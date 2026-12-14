import OneYTruth.Gap.NameShort

/-!
# Encoding closed digits into a power and one carry bit

When a digit equals the top of the head its bit is true and its new
ordinal part is zero. The next bit is stored after the ordinal part
of the previous digit. Thus a whole word needs only one outer bit.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}

variable {m : ℕ}

noncomputable def shade (H : HeadData V) (x : O H) (e : Bool) : O H :=
  if e then next H (split H x (zNum H)) else split H x (zNum H)

theorem shade_lt (H : HeadData V) {x y : O H} (h : x < y) (e d : Bool) :
    shade H x e < shade H y d := by
  have m : split H x (zNum H) < split H y (zNum H) := split_lt H (.inl h)
  have p := split_limit H m
  have l := lt_next H (split H y (zNum H))
  cases e <;> cases d
  · exact m
  · exact m.trans l
  · exact p
  exact p.trans l

theorem shade_def {x y : X → O H} (e : Bool) (u : Term Γ (fun t => digit H (x t)))
    (v : Term Γ (fun t => digit H (y t))) :
    Def V Γ (fun t => shade H (x t) e = y t) := by
  cases e
  · exact split_def u v
  have h := (Point.of_digit u).split.next
  exact Def.comp h (fun t => (t,y t)) (by
    rintro _ (rfl|⟨p,rfl⟩)
    · exact v
    exact .inl p.property)

def Ahead (H : HeadData V) (e : Bool) (u : Fin m → O H) (f : Bool) (v : Fin m → O H) :=
  (e = false ∧ f = true) ∨ (e = f ∧ toLex u < toLex v)

structure Fold (C : Coding H T) (m : ℕ) (b : W) where
  tag : W → Bool → (Fin m → O H) → Prop
  total : ∀ x, Mem T x b → ∃ e u, tag x e u
  strict : ∀ {x y e f u v}, Mem T x b → Mem T y b → Mem T x y →
    tag x e u → tag y f v → Ahead H e u f v
  unique : ∀ {x e f u v}, Mem T x b → tag x e u → tag x f v → e = f ∧ u = v
  read : ∀ {X : Type} {Γ : Set (X → U)} {x : X → W} (e : Bool) (u : X → Fin m → O H),
    C.Computed Γ x → (∀ j, Term Γ (fun t => digit H (u t j))) →
    Def V Γ (fun t => tag (x t) e (u t))

structure Alphabet (C : Coding H T) (a : W) where
  tag : W → Bool → O H → Prop
  total : ∀ x, Mem T x a → ∃ e u, tag x e u
  strict : ∀ {x y e f u v}, Mem T x a → Mem T y a → Mem T x y →
    tag x e u → tag y f v → (e = false ∧ f = true) ∨ e = f ∧ u < v
  unique : ∀ {x e f u v}, Mem T x a → tag x e u → tag x f v → e = f ∧ u = v
  read : ∀ {X : Type} {Γ : Set (X → U)} {x : X → W} (e : Bool) (u : X → O H),
    C.Computed Γ x → Term Γ (fun t => digit H (u t)) →
    Def V Γ (fun t => tag (x t) e (u t))

namespace Alphabet
variable (D : Alphabet C a) (F : Fold C m b)

def Cons (i j : W) (e : Bool) (v : Fin (m+1) → O H) :=
  ∃ u f, D.tag i e u ∧ F.tag j f (Fin.tail v) ∧ shade H u f = v 0

theorem cons_total (mi : Mem T i a) (mj : Mem T j b) : ∃ e v, D.Cons F i j e v := by
  obtain ⟨e,x,h⟩ := D.total _ mi
  obtain ⟨f,v,t⟩ := F.total _ mj
  exact ⟨e,Fin.cons (shade H x f) v,x,f,h,by simpa using t,by simp⟩

theorem cons_unique {e d : Bool} {u v : Fin (m+1) → O H}
    (mi : Mem T i a) (mj : Mem T j b) (p : D.Cons F i j e u) (q : D.Cons F i j d v) :
    e = d ∧ u = v := by
  obtain ⟨x,f,h,r,w⟩ := p
  obtain ⟨y,g,t,s,z⟩ := q
  obtain ⟨rfl,rfl⟩ := D.unique mi h t
  obtain ⟨rfl,eq⟩ := F.unique mj r s
  refine ⟨rfl,funext fun n => ?_⟩
  cases n using Fin.cases with
  | zero => exact w.symm.trans z
  | succ n => exact congrFun eq n

theorem cons_strict {e d : Bool} {u v : Fin (m+1) → O H}
    (mi : Mem T i a) (mj : Mem T j b) (ms : Mem T s a) (mt : Mem T t b)
    (l : Thin.Index.Before T i j s t) (p : D.Cons F i j e u) (q : D.Cons F s t d v) :
    Ahead H e u d v := by
  obtain ⟨x,f,h,r,w⟩ := p
  obtain ⟨y,g,t',s',z⟩ := q
  have first (a : shade H x f < shade H y g) : toLex u < toLex v :=
    ⟨0,fun n m => (Fin.not_lt_zero _ m).elim,by change u 0 < v 0; rwa [← w,← z]⟩
  rcases l with l|⟨rfl,l⟩
  · rcases D.strict mi ms l h t' with c|⟨rfl,k⟩
    · exact .inl c
    exact .inr ⟨rfl,first (shade_lt H k f g)⟩
  obtain ⟨rfl,rfl⟩ := D.unique mi h t'
  refine .inr ⟨rfl,?_⟩
  rcases F.strict mj mt l r s' with ⟨rfl,rfl⟩|⟨rfl,n,eq,k⟩
  · exact first (lt_next H _)
  refine ⟨n.succ,?_,k⟩
  intro i h
  cases i using Fin.cases with
  | zero => exact w.symm.trans z
  | succ i => exact eq _ (Fin.succ_lt_succ_iff.mp h)

theorem cons_read {x y : X → W} (e : Bool) (u : X → Fin (m+1) → O H)
    (p : C.Computed Γ x) (q : C.Computed Γ y)
    (t : ∀ j, Term Γ (fun z => digit H (u z j))) :
    Def V Γ (fun z => D.Cons F (x z) (y z) e (u z)) := by
  let R := fun (z : X × O H) f => D.tag (x z.1) e z.2 ∧ F.tag (y z.1) f (Fin.tail (u z.1)) ∧
    shade H z.2 f = u z.1 0
  have h : Def V (up Γ (digit H)) (fun z => ∃ f, R z f) := by
    refine Def.any H.carrier ?_
    intro f
    exact (D.read e Prod.snd (p.fst _) (Term.snd _ _)).and
      ((F.read f (fun z => Fin.tail (u z.1)) (q.fst _) (fun j => (t j.succ).fst _)).and
        (shade_def f (Term.snd _ _) ((t 0).fst _)))
  exact h.ex (digit_bound H)

#print axioms cons_strict
#print axioms cons_read
end Alphabet
end OmegaY.PTO.Gap.Thin.HeadClock
