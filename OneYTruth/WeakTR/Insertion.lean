import OneYTruth.WeakTR.Absorb
import OneYTruth.WeakTR.Series

/-! Produce a single internally coded chain of consecutive lower insertions. All larger intervals starting at the same point absorb every prefix of it. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Spacing
variable {D T U' : Obj A} {op : Class₂ A}

structure Series (op : Class₂ A) (j x : Obj A) (f : N → Obj A) : Prop where
  code : Indexed f
  start : f A.raw.zero = x
  ord : ∀ k, IsOrd (f k)
  next : ∀ k, op j (pair (f k) (f (A.raw.S k)))

variable (c : Scale T op) {F : N → Obj A}
include c

theorem series (l : mem j T) (u : IsOrd x) : ∃ f, Series op j x f := by
  let J (v w : Obj A) := IsOrd v → op j (pair v w)
  have d : WRel J := by
    intro X Γ a b h k
    exact (Defined.arithmetic s h.ordinal).imp (c.wide (.const _ j) (h.pair k))
  have t (v) : ∃ w, J v w := by
    by_cases p : IsOrd v
    · obtain ⟨w,k⟩ := total s c l v p
      exact ⟨w,fun _ => k⟩
    exact ⟨x,fun q => (p q).elim⟩
  obtain ⟨f,g,z,k⟩ := dep s (J:=J) d t x
  have p : ∀ i, IsOrd (f i) :=
    along s (Q:=IsOrd) g (fun h => Defined.arithmetic s h.ordinal)
      (by rwa [z]) (fun i p => ((c.eq _ l _ _).mp (k i p)).1)
  exact ⟨f,g,z,p,fun i => k i (p i)⟩

theorem Series.fits (t : Series op j x F) (h : mem i T) (l : mem j i)
    (k : op i (pair x z)) :
    ∀ n, mem (F n) z ∧ op i (pair (F n) z) := by
  let Q (y : Obj A) := mem y z ∧ op i (pair y z)
  have d : Wide Q := by
    intro X Γ y a
    exact (Defined.arithmetic s (a.mem (.const _ z))).and
      (c.wide (.const _ i) (a.pair (.const _ z)))
  refine along s (Q:=Q) t.code d ?_ ?_
  · rw [t.start]
    exact ⟨((c.eq _ h _ _).mp k).2.1,k⟩
  intro n a
  exact absorb c h l a.2 (t.next n)

theorem Series.grows (t : Series op j x F) (h : mem j T) {m n : N}
    (u : B.test lessIndex m n) : mem (F m) (F n) := by
  have w (i) : mem (F i) (F (A.raw.S i)) := ((c.eq _ h _ _).mp (t.next i)).2.1
  exact monotone s t.code (fun i z e => (t.ord _).1 _ (w i) _ e)
    ((A.succ _ _).mpr u) (w m)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Series.unit (t : Series op (num A A.raw.zero) x F)
    (l : mem (num A A.raw.zero) T) (n : N) :
    Levels.Before (SetTree.V A) (F n) (F (A.raw.S n)) :=
  Next.unit (t.ord _) ((c.eq _ l _ _).mp (t.next _))

#print axioms Series.fits
#print axioms Series.grows
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
