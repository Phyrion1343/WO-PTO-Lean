import OneYTruth.WeakTR.PortCopyEquations

/-! §1.3. The old payer is the actual end column. Every copy may pick its own cut. The same proof applies after dropping any initial cuts and re-indexing the rest. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem moved_unique (p : Transport D K f g) (q : Transport D K f g') : g = g' :=
  SetTree.ext (fun x => (p x).trans (q x).symm)

theorem moved_word (p : Word (zero A) d f) (w : WRel K) (k : Single K) (q : OnLetters K f)
    (r : Transport Eq K f g) : Word (zero A) d g := by
  have l := unchanged p.finish
  obtain ⟨_,u,v⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    w l.single k p
  exact moved_unique v r ▸ v.word p u l k q

def Sewn (f f' g k x u v j : Obj A) :=
  (∃ w, lookup f x w ∧ lookup f' v w) ∨
    ∃ n m, Register.Later n k ∧ mem m j ∧ Stitched f f' g n x u v m

structure CopiesOf (f f' g x u j a d e : Obj A) : Prop where
  ord : IsOrd u
  count : IsOrd a
  words : HasWords f d
  after : HasWords f' e
  earlier : Earlier f d
  chains : Chains f
  payment : Link f j u x
  single : ∀ k, Le k a → Single (Image g k)
  full : ∀ k, Le k a → ∀ i, mem i u → ∃ v, Image g k i v
  fixed : ∀ k, Le k a → ∀ i, mem i x → Image g k i i
  same : ∀ k, Le k a → ∀ i v, mem i u → i ≠ x → Image g k i v → Copied f f' g k i v
  first : ∀ k, Le k a → ∀ v, Image g k x v → Sewn f f' g k x u v j
  all : ∀ y z i, Link f' i y z → ∃ k t, Le k a ∧ mem t u ∧ Image g k t y

variable (h₀ : CopiesOf f f' g x u j a d e)
include h₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CopiesOf.onLetters (q : lookup f u w) (l : Le k a) : OnLetters (Image g k) w := by
  obtain ⟨_,_,z⟩ := h₀.words.2 _ _ q
  intro a b x l₀
  have m : Link f b u x := ⟨_,q,_,_,l₀,(z.limits l₀).2.1,.inr rfl⟩
  exact h₀.full k l _ (h₀.earlier _ _ _ m).2

theorem CopiesOf.repeated : Repeated f f' g x u j a d := by
  have h := h₀.words
  have p := h₀.after
  refine ⟨h₀.ord,h₀.count,(h₀.payment.pos h).2,h,h₀.earlier,h₀.chains,h₀.payment,
    h₀.single,h₀.full,h₀.fixed,
    fun _ a _ _ b c v => (h₀.same _ a _ _ b c v).mirror h p,?_,h₀.all⟩
  intro k q v o
  rcases h₀.first _ q _ o with ⟨w,r,t⟩|⟨n,m,b,c,y⟩
  · exact .inl (fun _ _ => (Link.address p t).trans (Link.address h r).symm)
  obtain ⟨w,r,_,_,l⟩ := h₀.payment
  obtain ⟨_,_,u'⟩ := h.2 _ _ r
  have a₀ : Le n a := .inl (q.down h₀.count b.1)
  exact .inr ⟨_,_,b,c,y.split h p r (.inl ((u'.span l).2.down u'.finish c))
    (fun _ => moved_word s u' (image_low s _ _) (h₀.single _ a₀) (h₀.onLetters r a₀))⟩

theorem CopiesOf.preserves : Chains f' := (h₀.repeated s).preserves s

#print axioms CopiesOf.preserves
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
