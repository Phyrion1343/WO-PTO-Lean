import OneYTruth.WeakTR.PortAssemble

/-! Proof of (1) for the word component constructed for the actual list. Columns outside the block use the same address map but are fixed pointwise. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem unchanged_word (p : Word (zero A) d f) (v : Single K)
    (l : ∀ a b x, mem (triple a b (Addr x)) f → K x x) :
    Transport Eq K f f := by
  intro z
  constructor
  · intro y
    obtain ⟨a,b,x,rfl,_⟩ := p.bounded _ y
    refine ⟨_,y,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    by_cases e : ∃ u, x = Addr u
    · obtain ⟨u,rfl⟩ := e
      exact .inl ⟨_,_,rfl,rfl,l _ _ _ y⟩
    exact .inr ⟨fun u h => e ⟨u,h⟩,rfl⟩
  rintro ⟨_,y,_,_,_,_,_,_,rfl,rfl,rfl,rfl,⟨u,w,rfl,rfl,q⟩|⟨_,rfl⟩⟩
  · rwa [v q (l _ _ _ y)]
  exact y

variable (p₀' : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
include p₀' r₀

variable (z₀ : Exact (ValueAt f g h t x u) e f')
include z₀

theorem Input.copied (n : Le k a) (m : mem i u) (q : i ≠ x)
    (y : Image h k i v) : Copied f f' h k i v := by
  obtain ⟨w,l⟩ := p₀'.all _ m
  obtain ⟨_,c,r⟩ := p₀'.words.2 _ _ l
  have fixed (t : ∀ j, mem j i → Image h k j j) (e : i = v) : Copied f f' h k i v := by
    subst v
    refine ⟨_,_,l,original_word s r₀ z₀ m l,unchanged_word r (r₀.single _) ?_⟩
    intro a b x h
    exact t _ (p₀'.prior _ _ _ ⟨_,l,_,_,h,(r.limits h).2.1,.inr rfl⟩).2
  rcases at_zero (n.ord r₀.count) with rfl|u₀
  · exact fixed (fun _ h => r₀.original s (r₀.ord.1 _ m _ h)) (r₀.single _ (r₀.original s m) y)
  rcases ((r₀.eq _ _ _).mp y).2.2 with ⟨j,h⟩|⟨_,b₀⟩
  · exact fixed (fun _ g => r₀.fixed n ((member_ord r₀.ord r₀.first).1 _ j _ g)) h
  obtain ⟨w',_,z⟩ := p₀'.shift s r₀ n (.inl m) l r
  exact ⟨_,_,l,(assembled r₀ z₀ b₀).mpr (.inr ⟨u₀,.inl ⟨q,_,l,z⟩⟩),z⟩

theorem Input.sewn (n : Le k a) (y : Image h k x v) : Sewn f f' h k x u v j := by
  obtain ⟨w,q⟩ := p₀'.column s r₀ n r₀.first
  have l := (assembled r₀ z₀ (r₀.block y (.inr rfl))).mpr q
  rcases q with ⟨_,v⟩|⟨_,⟨e,_⟩|⟨_,k',m,c,g,w₀,y',z,e,r,s,t,o,p,b⟩⟩
  · exact .inl ⟨_,v,l⟩
  · exact (e rfl).elim
  exact .inr ⟨_,_,c,(p₀'.cuts.at_index g).2.1,_,_,_,_,_,r,s,l,t,o,p,b⟩

theorem Input.actual : CopiesOf f f' h x u j a d e :=
  ⟨r₀.ord,r₀.count,p₀'.words,p₀'.hasWords s r₀ z₀,p₀'.prior,p₀'.chains,p₀'.pay,
    fun _ _ => r₀.single _,fun _ n _ => r₀.full n,fun _ n _ => r₀.fixed n,
    fun _ n _ _ => p₀'.copied s r₀ z₀ n,fun _ n _ => p₀'.sewn s r₀ z₀ n,
    fun _ _ _ l => by obtain ⟨_,m,_⟩ := l; exact r₀.all s (z₀.get.mp m).1⟩

theorem Input.preserves : Chains f' := (p₀'.actual s r₀ z₀).preserves s

#print axioms Input.preserves
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
