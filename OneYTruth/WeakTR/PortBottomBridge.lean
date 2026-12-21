import OneYTruth.WeakTR.PortBottomInterval

/-! The bottom tree satisfies the same bridge equations as a low positive row. At every positive copy the bridge starts at the preceding image of the true payer's parent. -/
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

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}


variable (b₀' : Preorder K d) (r₀ : AddressMap x u a b g e h)
    (u₀' : mem u d) (q₀' : Trace K u x)
include b₀' r₀ u₀' q₀'

omit q₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem old_bottom : Row K u :=
  ⟨r₀.ord,b₀'.low,b₀'.single,fun _ _ m l => b₀'.back (b₀'.ord.1 _ u₀' _ m) l⟩

omit q₀' [Nonempty R] in
theorem bottom_initial (l : mem i u) (p : K i j) : Bottom K g x u i j := by
  have v := b₀'.back (b₀'.ord.1 _ u₀' _ l) p
  exact ⟨_,_,r₀.initial s l,.inl ⟨.inl rfl,_,p,r₀.initial s (r₀.ord.1 _ l _ v)⟩⟩

theorem bottom_nonroot (n : Le k a) (l : mem i u) (q : i ≠ x)
    (r : Image h k i v) (p : K i j) : ∃ z, Image h k j z ∧ Bottom K g x u v z := by
  have w := b₀'.back (b₀'.ord.1 _ u₀' _ l) p
  rcases ((r₀.eq _ _ _).mp r).2.2 with ⟨t,rfl⟩|⟨t,o⟩
  · exact ⟨_,r₀.fixed n ((member_ord r₀.ord r₀.first).1 _ t _ w),
      bottom_initial s b₀' r₀ u₀' l p⟩
  have m : mem x i := t.resolve_right (Ne.symm q)
  obtain ⟨_,y,z⟩ := b₀'.over s u₀' q₀' (.inl l) m
  obtain rfl := b₀'.single y p
  obtain ⟨_,z₀⟩ := r₀.full n (r₀.ord.1 _ l _ w)
  exact ⟨_,z₀,_,_,o,.inl ⟨.inr q,_,y,r₀.block z₀ z⟩⟩

theorem bottom_parent (n : Le k a) (q : Register.Later k' k)
    (r : Image h k x v) :
    ∃ y z, K u y ∧ mem y u ∧ Trace K y x ∧ Image h k' y z ∧ Bottom K g x u v z := by
  obtain ⟨y,t,l⟩ := b₀'.over s u₀' q₀' (.inr rfl) r₀.first
  have y₀ := b₀'.back u₀' t
  obtain ⟨_,z₀⟩ := r₀.full (.inl (n.down r₀.count q.1)) y₀
  have g := q₀'.tail s b₀'.inside u₀' b₀'.low b₀'.single t
    (fun e => SetTree.irrefl _ (e ▸ r₀.first))
  exact ⟨_,_,t,y₀,g,z₀,_,_,r₀.block r (.inr rfl),.inr ⟨rfl,_,_,q,t,r₀.block z₀ l⟩⟩

theorem bottom_copies : Copies K (Bottom K g x u) h x u a := by
  refine ⟨r₀.count,old_bottom b₀' r₀ u₀',bottom_low s b₀'.low _ _ _,?_,?_⟩
  · intro k n
    exact ⟨r₀.first,image_low s _ _,r₀.single _,fun _ => r₀.full n,fun _ => r₀.fixed n,
      fun _ _ _ l q r p => bottom_nonroot s b₀' r₀ u₀' q₀' n l q r p⟩
  intro k v n y
  rcases at_zero (n.ord r₀.count) with rfl|t
  · obtain rfl := r₀.single _ y (r₀.original s r₀.first)
    exact .inl (fun _ p => bottom_initial s b₀' r₀ u₀' r₀.first p)
  obtain ⟨_,q⟩ := precedes (n.up (omega_ord _) r₀.copies) t
  obtain ⟨_,_,_,m,h,t,v⟩ := bottom_parent s b₀' r₀ u₀' q₀' n q y
  exact .inr ⟨_,_,_,q,m,h,t,v⟩

#print axioms bottom_copies
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
