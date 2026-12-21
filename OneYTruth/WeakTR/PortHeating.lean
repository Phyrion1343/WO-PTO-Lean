import OneYTruth.WeakTR.PortHeatMap

/-! Heating along a real cone. The repeated block is [c,c+s] and the old symbols above it follow in their original order. -/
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

theorem heating (p : InPort c d) (o : IsOrd d) (q : Le c u) (r : IsOrd u) :
    ∃ g t a b w e, Heating c d u g t a b w ∧ Raise c g t d e ∧ CutsMap (Raise c g t) d e := by
  obtain ⟨l,v,m⟩ := ordinal_next o
  have f : Wide (fun x => Le c x) := fun h => le_def s (.const _ c) h
  obtain ⟨a,h⟩ := Wide.separate s (P:=fun x => Le c x) f l
  have x (z) : mem z a ↔ Le c z ∧ Le z d :=
    (h z).trans ((and_congr_left' (before_mem m v z)).trans and_comm)
  have j : Ordered a mem := by
    refine ⟨fun i j => Defined.arithmetic s (i.mem j),fun _ _ => SetTree.irrefl _,
      fun _ _ i j => SetTree.Build.compare _ _ (((x _).mp i).2.ord o)
        (((x _).mp j).2.ord o),fun _ _ _ _ _ y i j => (((x _).mp y).2.ord o).1 _ j _ i,?_⟩
    intro z _ u
    obtain ⟨i,k,y⟩ := SetTree.regular z u
    exact ⟨_,k,fun _ p l => y _ l p⟩
  obtain ⟨g,b,y⟩ := j.positions s
  obtain ⟨t,w,z⟩ := sum_scale s r (y.ordinal j)
  have v₀ : Heating c d u g t a b w := ⟨p,o,q,x,y,j,z⟩
  obtain ⟨i,e,k,n⟩ := v₀.full p.2 (.inr rfl)
  have k₀ : Raise c g t d e := .inr ⟨_,k,n⟩
  exact ⟨_,_,_,_,_,_,v₀,k₀,(v₀.embeds k₀).cutsMap s (raise_low s c g t) o⟩

def RealAbove (f c : Obj A) := ∀ i x, AtPos f i x → Le c i → ∃ y, x = Addr y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RealAbove.stays (h : RealAbove f c) (p : Word (zero A) d f)
    (q : InPort c d) (g t : Obj A) : Stays (Raise c g t) f := by
  intro a b x v n
  have m := (p.limits v).2
  have r := Le.ord q.2 p.finish
  have l : mem b c := by
    rcases SetTree.Build.compare _ _ (m.2.ord p.finish) r with z|z
    · exact z
    obtain ⟨_,k⟩ := h b x ⟨_,_,v,m.1,.inr rfl⟩ (z.symm.imp id Eq.symm)
    exact (n _ k).elim
  exact ⟨.inl ⟨r.1 _ l _ m.1,rfl⟩,.inl ⟨l,rfl⟩⟩

variable (h₀ : Heating c d u g t a b w)
include h₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.place (l : Le c j) (r : Le j u) : Place (Raise c g t) d c j := by
  refine ⟨h₀.pivot,?_⟩
  intro i i' z v
  have o := h₀.add.ord (h₀.scale.start.ord h₀.scale.ord)
  have p := h₀.scale.start.ord h₀.scale.ord
  rcases SetTree.Build.compare _ _ (z.ord h₀.ord) o with m|m
  · obtain rfl := h₀.single (.inl ⟨m,rfl⟩) v
    have k := l.down (r.ord p) m
    exact ⟨iff_of_true m k,iff_of_false (fun a => SetTree.irrefl _ (a.up o m))
      (fun a => SetTree.irrefl _ (a.up (r.ord p) k))⟩
  have ci : Le c i := m.symm.imp id Eq.symm
  obtain ⟨_,y,f,y₀⟩ := h₀.full ci z
  have eq := h₀.single (.inr ⟨_,f,y₀⟩) v
  subst i'
  have k := (h₀.scale.bound y₀).2
  have l₀ := r.chain k.1 (member_ord h₀.scale.ord k.2)
  exact ⟨iff_of_false (opposite (z.ord h₀.ord) ci)
    (opposite (member_ord h₀.scale.ord k.2) l₀),iff_of_true ci l₀⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.duplicate (p : Word (zero A) d f)
    (m : CutsMap (Raise c g t) d e) (q : Transport (Raise c g t) K f f')
    (l : Le c j) (r : Le j u) : Address f' j y ↔ ∃ x, Address f c x ∧ K x y := by
  exact q.address p (h₀.place l r) m

#print axioms heating
#print axioms Heating.duplicate
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
