import OneYTruth.WeakTR.WalkLimits

/-! A uniform rank for any number of successive lower splittings. Allocate the outer port after fixing the order of marks and the existing coordinates. -/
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
  {p q l : X → Obj A} {a b d f i j x y z t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Spacing
variable {D T U' : Obj A} {op : Class₂ A}

structure Bank (op : Class₂ A) (T b i : Obj A) : Prop where
  base : IsOrd b
  cap : IsOrd i
  start : mem b i
  inside : ClosedAt op T i
  rule : ∀ j, mem j T → ∀ x y, op j (pair x y) ↔ Next op j x y
  wide : WRel op
  ord : IsOrd T

theorem bank (o : IsOrd T) (p : IsOrd b) : ∃ op i, Bank op T b i := by
  obtain ⟨a,v,m⟩ := ordinal_next o
  obtain ⟨q,h⟩ := create s v
  obtain ⟨i,z⟩ := total s h m.1 b p
  obtain ⟨l,k,w,_⟩ := (h.eq _ m.1 _ _).mp z
  exact ⟨q,i,p,l,k,w,fun j e => h.eq j (v.1 _ m.1 _ e),h.wide,o⟩

variable (r : Bank op T b i) {F G : N → Obj A}
include r
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bank.scale : Scale T op := ⟨r.wide,r.ord,r.rule⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bank.single (p : mem j T) (l : mem x i) (v : op j (pair x y)) : mem y i := by
  obtain ⟨z,t,k⟩ := r.inside _ p _ l
  exact ((r.rule _ p _ _).mp k).unique ((r.rule _ p _ _).mp v) ▸ t

theorem Bank.safe (u : Run op F x G) (l : mem x i) (p : ∀ k, mem (F k) T) :
    ∀ k, mem (G k) i := by
  refine along s (Q:=fun y => mem y i) u.1
    (fun h => Defined.arithmetic s (h.mem (.const _ i))) ?_ ?_
  · rwa [u.2.1]
  exact fun k h => r.single (p k) h (u.2.2 k).2

theorem Bank.segment (p : mem j T) (l : mem x i) :
    ∃ F, Series op j x F ∧ (∀ n, mem (F n) i) ∧
      (∀ a z, mem a T → mem j a → op a (pair x z) → ∀ n, mem (F n) z ∧ op a (pair (F n) z)) := by
  obtain ⟨F,g⟩ := series s r.scale p (member_ord r.cap l)
  exact ⟨F,g,r.safe s (F:=fun _ => j) ⟨g.code,g.start,fun n => ⟨g.ord n,g.next n⟩⟩ l
    (fun _ => p),fun _ _ h k a => g.fits s r.scale h k a⟩

theorem Bank.replace (p : mem j T) (l : mem x i) (w : op j (pair x y))
    (f : Indexed F) (d : ∀ k, mem (F k) j) :
    ∃ G, Run op F x G ∧ ∀ k, mem (G k) y ∧ mem (G k) i := by
  obtain ⟨G,u⟩ := walk s r.scale f (fun k => r.ord.1 _ p _ (d k)) (member_ord r.cap l)
  refine ⟨G,u,fun k => ?_⟩
  have t := (u.bounded s r.scale p w d k).1
  exact ⟨t,r.cap.1 _ (r.single p l w) _ t⟩

#print axioms Bank.segment
#print axioms Bank.replace
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
