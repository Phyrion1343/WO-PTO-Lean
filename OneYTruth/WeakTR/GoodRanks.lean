import OneYTruth.WeakTR.RouteMin

/-! One common countable ordinal ranks all good positions in a fixed domain. Use the collapse of the strict reachability relation, so no Kleene–Brouwer extension is needed here. -/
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

structure History (J : Class₂ A) (d g : Obj A) : Prop where
  eq : ∀ x a, mem x d → ¬Bad J x → Graph.Entry (SetTree.V A) g x a →
    ∀ v, mem v a ↔ ∃ z, mem z d ∧ ¬Bad J z ∧ Below J d z x ∧ Graph.Entry (SetTree.V A) g z v

variable {g : Obj A} (h : History J d g)

def At (J : Class₂ A) (d g x a : Obj A) :=
  mem x d ∧ ¬Bad J x ∧ Graph.Entry (SetTree.V A) g x a

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem History.trans (h : History J d g) (u : At J d g x a) : SetTree.Build.Trans a := by
  have r := h.eq x a u.1 u.2.1 u.2.2
  intro y p z q
  obtain ⟨v,m,k,l,b⟩ := (r _).mp p
  obtain ⟨w,n,c,f,t⟩ := (h.eq v y m k b _).mp q
  exact (r _).mpr ⟨w,n,c,Below.trans m l f,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem History.ord (h : History J d g) (u : At J d g x a) : SetTree.Build.Ord a := by
  refine ⟨h.trans u,?_⟩
  intro y p
  obtain ⟨v,m,k,_,b⟩ := (h.eq x a u.1 u.2.1 u.2.2 _).mp p
  exact h.trans (x:=v) ⟨m,k,b⟩

structure Ranking (J : Class₂ A) (d t : Obj A) (w : Class₂ A) : Prop where
  ord : SetTree.Build.Ord t
  wide : WRel w
  assigns : ∀ x, mem x d → ¬Bad J x → ∃ a, w x a
  valid : ∀ x a, w x a → mem x d ∧ ¬Bad J x ∧ mem a t
  dec : ∀ x y a b, J x y → w x a → w y b → mem b a

theorem rank (p : WRel J) (d : Obj A) :
    ∃ t w, Ranking J d t w := by
  obtain ⟨g,u,k,e⟩ := collapse s (J:=J) p d
  have h : History J d g := ⟨e⟩
  obtain ⟨b,z,c⟩ := SetTree.closed u
  obtain ⟨t,m,_,l⟩ := height s c
  let R (x a : Obj A) := At J d g x a ∧ mem a u
  refine ⟨t,R,m,?_,?_,?_,?_⟩
  · intro X Γ x a i j
    exact ((Defined.arithmetic s (i.mem (.const _ d))).and
      ((Bad.wide s (J:=J) p i).neg.and
        (Defined.arithmetic s ((Expr.const _ g).entry i j)))).and
          (Defined.arithmetic s (j.mem (.const _ u)))
  · intro x a q
    obtain ⟨y,w,v⟩ := k x a q
    exact ⟨y,⟨a,q,v⟩,w⟩
  · rintro x a ⟨v,n⟩
    exact ⟨v.1,v.2.1,(l _).mpr ⟨c.trans _ z _ n,h.ord v⟩⟩
  rintro x y a b j ⟨⟨r,t,w⟩,_⟩ ⟨⟨f,h,q⟩,_⟩
  exact (e _ _ r t w _).mpr ⟨_,f,h,direct f j,q⟩

#print axioms rank
end Play
end Countable
end Inner

end OneY.WeakTR.Source
