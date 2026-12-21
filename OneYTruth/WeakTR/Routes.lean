import OneYTruth.WeakTR.BadRegion

/-! Transitive closure within a countable set, using the internal sets closed under one move. All stages and parameters are internal. -/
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

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

def Stable (J : Class₂ A) (d c : Obj A) :=
  ∀ x, mem x d → mem x c → ∀ y, mem y d → J x y → mem y c

def Reach (J : Class₂ A) (d x y : Obj A) :=
  ∀ c, mem x c → Stable J d c → mem y c

def Below (J : Class₂ A) (d y x : Obj A) :=
  ∃ z, mem z d ∧ J x z ∧ Reach J d z y

theorem stable_def (e : WRel J) (b : Shown B Γ p) : Defined B Γ (fun i => Stable J d (p i)) := by
  refine allObj s ?_
  intro Y Δ π m x h
  refine (Defined.arithmetic s (h.mem (.const _ d))).imp
    ((Defined.arithmetic s (h.mem (b.comp (m.ground B)))).imp (allObj s ?_))
  intro Z Θ ρ n y k
  exact (Defined.arithmetic s (k.mem (.const _ d))).imp
    ((e (h.comp (n.ground B)) k).imp (Defined.arithmetic s (k.mem (b.comp ((m.trans n).ground B)))))

theorem reach_def (e : WRel J) (d : Obj A) : WRel (Reach J d) := by
  intro X Γ x y a b
  refine allObj s ?_
  intro Y Δ π m z k
  exact (Defined.arithmetic s ((a.comp (m.ground B)).mem k)).imp
    ((stable_def s (J:=J) (d:=d) e k).imp (Defined.arithmetic s ((b.comp (m.ground B)).mem k)))

theorem below_def (e : WRel J) (d : Obj A) : WRel (Below J d) := by
  intro X Γ x y a b
  refine exObj s ?_
  intro Y Δ π m z k
  exact (Defined.arithmetic s (k.mem (.const _ d))).and
    ((e (b.comp (m.ground B)) k).and (reach_def s (J:=J) e d k (a.comp (m.ground B))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reach.trans (u : Reach J d x y) (v : Reach J d y z) : Reach J d x z :=
  fun c a b => v c (u c a b) b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem direct (l : mem y d) (e : J x y) : Below J d y x :=
  ⟨y,l,e,fun _ a _ => a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem link (l : mem x d) (e : Below J d y x) : Reach J d x y := by
  obtain ⟨z,m,u,t⟩ := e
  exact fun c a b => t _ (b x l a z m u) b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Below.trans (l : mem y d) (e : Below J d y x) (v : Below J d z y) :
    Below J d z x := by
  obtain ⟨w,m,u,t⟩ := e
  exact ⟨w,m,u,t.trans (link l v)⟩

theorem first (e : WRel J) (l : mem x d) (r : Reach J d x y) :
    y = x ∨ Below J d y x := by
  let P (z : Obj A) := z = x ∨ Below J d z x
  have p : Wide P := fun h => (Defined.arithmetic s (h.eq (.const _ _))).or
    (below_def s (J:=J) e d h (.const _ _))
  obtain ⟨c,k⟩ := Wide.separate s (P:=P) p d
  refine ((k y).mp (r c ((k x).mpr ⟨l,.inl rfl⟩) ?_)).2
  intro u a b v t g
  refine (k _).mpr ⟨t,.inr ?_⟩
  rcases ((k u).mp b).2 with rfl|w
  · exact direct t g
  exact Below.trans a w (direct t g)

#print axioms first
end Play
end Countable
end Inner

end OneY.WeakTR.Source
