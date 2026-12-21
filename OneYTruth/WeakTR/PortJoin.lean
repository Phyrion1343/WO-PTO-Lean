import OneYTruth.WeakTR.PortWord

/-! Composition at a common endpoint retains both segments, even if their values and their namespaces coincide. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

def Join (f g h : Obj A) := ∀ z, mem z h ↔ mem z f ∨ mem z g

variable {h : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.part (j : Join f g h) :
    Part h i a b x ↔ Part f i a b x ∨ Part g i a b x := by
  unfold Part
  rw [j,or_and_right]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.read (j : Join f g h) :
    AtPos h i x ↔ AtPos f i x ∨ AtPos g i x := by
  simp only [AtPos,j.part,exists_or]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.word (j : Join f g h) (u : Word a c f) (v : Word c b g)
    (w : IsFinite h) : Word a b h := by
  have y := u.finish
  have t := v.finish
  refine ⟨t,u.order.chain v.order t,w,?_,?_,?_⟩
  · intro z l
    rcases (j _).mp l with p|p
    · obtain ⟨i,k,x,rfl,l,m,q⟩ := u.bounded _ p
      exact ⟨_,_,_,rfl,l,m,q.chain v.order t⟩
    obtain ⟨i,k,x,rfl,l,m,q⟩ := v.bounded _ p
    exact ⟨_,_,_,rfl,u.order.chain l (member_ord (q.ord t) m),m,q⟩
  · intro i l
    rcases (sides t u.order v.order).mp l with k|k
    · obtain ⟨i,k,x,p⟩ := u.reads _ k
      exact ⟨_,_,_,j.part.mpr (.inl p)⟩
    obtain ⟨i,k,x,p⟩ := v.reads _ k
    exact ⟨_,_,_,j.part.mpr (.inr p)⟩
  intro i x y z x' y' z' r q
  rcases j.part.mp r with r|r <;> rcases j.part.mp q with q|q
  · exact u.single _ _ _ _ _ _ _ r q
  · exact (opposite u.finish (u.span r).2 (v.span q).1).elim
  · exact (opposite u.finish (u.span q).2 (v.span r).1).elim
  exact v.single _ _ _ _ _ _ _ r q

theorem join (u : Word a c f) (v : Word c b g) : ∃ h, Word a b h ∧ Join f g h := by
  obtain ⟨h,l,p⟩ := SmallSet.union s u.finite v.finite
  exact ⟨_,Join.word p u v l,p⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.before (j : Join f g h) (u : Word a c f) (v : Word c b g)
    (l : Le i c) : Part h i d e x ↔ Part f i d e x :=
  j.part.trans (or_iff_left (fun k => opposite u.finish l (v.span k).1))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.after (j : Join f g h) (u : Word a c f) (l : mem c i) :
    Part h i d e x ↔ Part g i d e x :=
  j.part.trans (or_iff_right (fun k => opposite u.finish (u.span k).2 l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Join.unique (u : Join f g h) (v : Join f g x) : h = x :=
  SetTree.ext fun z => (u z).trans (v z).symm

theorem join_def (u : Shown B Γ p) (v : Shown B Γ q) (a : Shown B Γ l) :
    Defined B Γ (fun y => Join (p y) (q y) (l y)) := by
  refine allObj s ?_
  intro Y Δ π m z h
  let t := m.ground B
  exact Defined.arithmetic s ((h.mem (a.comp t)).iff
    ((h.mem (u.comp t)).or (h.mem (v.comp t))))

#print axioms join
#print axioms Join.before
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
