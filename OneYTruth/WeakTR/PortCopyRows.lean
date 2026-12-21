import OneYTruth.WeakTR.PortChains

/-! From the literal per-copy address equations to the real-chain bridge. Here m is the predecessor of the chosen seam and j is the actual payment position. -/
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

def Mirror (f f' g k x v : Obj A) :=
  ∀ i y, Link f' i v y ↔ ∃ z, Link f i x z ∧ Image g k z y

def Split (f f' g k x u v m : Obj A) :=
  ∀ i y, Link f' i v y ↔
    (Le i m ∧ ∃ z, Link f i u z ∧ Image g k z y) ∨ (mem m i ∧ Link f i x y)

def Starts (f f' g k x u v j : Obj A) :=
  (∀ i y, Link f' i v y ↔ Link f i x y) ∨
    ∃ l m, Register.Later l k ∧ mem m j ∧ Split f f' g l x u v m

structure Repeated (f f' g x u j a d : Obj A) : Prop where
  ord : IsOrd u
  count : IsOrd a
  position : IsOrd j
  words : HasWords f d
  earlier : Earlier f d
  chains : Chains f
  payment : Link f j u x
  single : ∀ k, Le k a → Single (Image g k)
  full : ∀ k, Le k a → ∀ i, mem i u → ∃ v, Image g k i v
  fixed : ∀ k, Le k a → ∀ i, mem i x → Image g k i i
  same : ∀ k, Le k a → ∀ i v, mem i u → i ≠ x → Image g k i v → Mirror f f' g k i v
  first : ∀ k, Le k a → ∀ v, Image g k x v → Starts f f' g k x u v j
  all : ∀ y z i, Link f' i y z → ∃ k t, Le k a ∧ mem t u ∧ Image g k t y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Link.pos (p : HasWords f d) (a : Link f i x y) :
    mem (zero A) i ∧ IsOrd i := by
  obtain ⟨_,h,_,_,m⟩ := a
  obtain ⟨_,_,v⟩ := p.2 _ _ h
  exact ⟨(v.span m).1,(v.span m).2.ord v.finish⟩

omit [Nonempty N] [Nonempty R] in
theorem image_low (g k : Obj A) : WRel (Image g k) :=
  fun i j => Defined.arithmetic s ((Expr.const _ g).entry ((Expr.const _ k).pair i) j)

variable (r₀ : Repeated f f' g x u j a d)
include r₀

theorem Repeated.bridges (v : mem (zero A) i) (o : IsOrd i) :
    Copies (BelowAt f u i) (Link f' i) g x u a := by
  have l := (r₀.earlier _ _ _ r₀.payment).2
  refine ⟨r₀.count,r₀.words.row s r₀.earlier r₀.ord i,link_low s _ _,?_,?_⟩
  · intro k m
    refine ⟨l,image_low s _ _,r₀.single k m,r₀.full k m,r₀.fixed k m,?_⟩
    intro y w z b q h t
    have n := r₀.ord.1 _ b _ (r₀.earlier _ _ _ t.2).2
    obtain ⟨v,p⟩ := r₀.full _ m _ n
    exact ⟨_,p,(r₀.same k m y w b q h i v).mpr ⟨z,t.2,p⟩⟩
  intro k w m l₀
  rcases r₀.first k m w l₀ with h|⟨k',n,b,p,q⟩
  · exact .inl (fun _ y => (h _ _).mpr y.2)
  rcases SetTree.Build.compare _ _ (member_ord r₀.position p) o with c|c
  · exact .inl (fun _ y => (q _ _).mpr (.inr ⟨c,y.2⟩))
  have z : Le i n := c.symm.imp id Eq.symm
  obtain ⟨y,e,r,t⟩ := r₀.chains.payer s r₀.words r₀.earlier r₀.ord r₀.payment v
    (z.up r₀.position p)
  obtain ⟨_,l⟩ := r₀.full k' (.inl (m.down r₀.count b.1)) _ r
  exact .inr ⟨_,_,_,b,r,t,l,(q _ _).mpr (.inl ⟨z,_,e,l⟩)⟩

#print axioms Repeated.bridges
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
