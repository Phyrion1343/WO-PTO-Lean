import OneYTruth.WeakTR.PortTailIndex

/-! The tail is an actual internal list of admissible cuts, with the same payer, payee and selected endpoint J. -/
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

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

theorem tail (p : ListAt f u x j a h) (q : Register.Later b a) :
    ∃ h', Tail h h' ∧ ListAt f u x j b h' := by
  have m := member_ord (omega_ord _) p.1
  have bound (i v) (t : Drop h i v) : InPort i b ∧ CutAt f u x j v := by
    obtain ⟨l,k,r,o⟩ := t
    obtain ⟨⟨_,e⟩,y⟩ := p.at_index o
    exact ⟨⟨l,(later_le r q (Le.ord e m) m).mp e⟩,y⟩
  obtain ⟨a',l,k⟩ := ordinal_next (member_ord m q.1)
  obtain ⟨w,y⟩ := SetTree.product_bound a' j
  let E (z : Obj A) := ∃ i v, z = pair i v ∧ Drop h i v
  have defE : Wide E := by
    intro X Γ z g
    refine exObj s ?_
    intro Y Δ π r i v
    refine exObj s ?_
    intro Z Θ ρ n m t
    let i' := v.comp (n.ground B)
    exact (Defined.arithmetic s ((g.comp ((r.trans n).ground B)).eq (i'.pair t))).and
      (drop_low s h i' t)
  obtain ⟨h',g⟩ := Wide.separate s (P:=E) defE w
  have r (z) : mem z h' ↔ E z := by
    refine (g _).trans (and_iff_right_of_imp ?_)
    rintro ⟨i,v,rfl,o⟩
    have l₀ := bound _ _ o
    exact y i v ((before_mem k l i).mpr l₀.1.2) l₀.2.1
  have t : Tail h h' := by
    intro i v
    rw [lookup,SetTree.entry_iff,r]
    constructor
    · rintro ⟨_,_,c,d⟩
      obtain ⟨rfl,rfl⟩ := pair_split c
      exact d
    exact fun l => ⟨_,_,rfl,l⟩
  have n := (omega_ord A).1 _ p.1 _ q.1
  refine ⟨_,t,n,?_,?_,?_⟩
  · intro z v
    obtain ⟨i,j,rfl,o⟩ := (r _).mp v
    exact ⟨_,_,rfl,bound i j o⟩
  · intro i v
    have y₀ := Le.up v.2 (omega_ord _) n
    obtain ⟨j',h₀,r'⟩ := Register.next_index y₀
    have o := member_ord (omega_ord _) r'
    have g' := (later_le h₀ q o m).mpr v.2
    obtain ⟨v',z⟩ := p.2.2.1 j' ⟨o.1 _ h₀.1 _ v.1,g'⟩
    exact ⟨_,(t _ _).mpr ⟨v.1,_,h₀,z⟩⟩
  intro i v v' e e'
  obtain ⟨_,x,k,b⟩ := (t _ _).mp e
  obtain ⟨_,x',k',b'⟩ := (t _ _).mp e'
  obtain rfl := later_same k k' (Le.ord (p.at_index b).1.2 m) (Le.ord (p.at_index b').1.2 m)
  exact p.2.2.2 b b'

#print axioms tail
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
