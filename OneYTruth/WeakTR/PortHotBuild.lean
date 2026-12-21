import OneYTruth.WeakTR.PortWarm

/-! Totality and uniqueness of every word of a hot payment. -/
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

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

variable (frm : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h)
include frm fire

include r₀

theorem Firing.build (l : Le k a) (n : mem i u) :
    ∃ z, HotColumn f l₀ c h x k i z ∧ ∃ e, Word (zero A) e z := by
  have ii := frm.tree.ord.1 _ fire.1.1.1 _ n
  obtain ⟨w,q⟩ := frm.word ii
  obtain ⟨_,d',v⟩ := frm.words.2 _ _ q
  rcases at_zero (l.ord r₀.count) with rfl|p
  · exact ⟨_,.inl ⟨rfl,q⟩,_,v⟩
  have o := (fire.payment frm).pos frm.words
  by_cases xi : i = x
  · subst i
    obtain ⟨b,t⟩ := precedes (l.up (omega_ord _) r₀.copies) p
    obtain ⟨y,z⟩ := r₀.full (.inl (l.down r₀.count t.1)) r₀.first
    obtain ⟨_,u⟩ := plus s o.2 (member_ord (l.ord r₀.count) t.1)
    obtain ⟨_,m,_,r⟩ := constant u.ord (u.le.down u.ord o.1) (Addr y)
    exact ⟨_,.inr ⟨p,.inl ⟨rfl,_,_,_,t,z,u,r⟩⟩,_,m⟩
  by_cases b : Warm f l₀ c x i
  · have y : OnLetters (Image h k) w := by
      intro a b z u
      exact r₀.full l (r₀.ord.1 _ n _ (frm.prior _ _ _
        ⟨_,q,_,_,u,(v.limits u).2.1,.inr rfl⟩).2)
    obtain ⟨_,t⟩ := plus s o.2 (l.ord r₀.count)
    obtain ⟨g',t',_,_,_,_,a₀,_,b₀⟩ :=
      heating s (b.height s frm fire ii ⟨_,q,v⟩) v.finish t.le t.ord
    obtain ⟨_,m,r⟩ := transport s (raise_low s c g' t') (image_low s h k)
      a₀.single (r₀.single _) v
    exact ⟨_,.inr ⟨p,.inr ⟨xi,_,q,.inl ⟨b,_,_,_,_,_,_,_,v,t,(heating_iff s).mpr a₀,r⟩⟩⟩,
      _,r.word v m b₀ (r₀.single _) y⟩
  obtain ⟨_,v',t⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    (image_low s h k) (unchanged v.finish).single (r₀.single _) v
  refine ⟨_,.inr ⟨p,.inr ⟨xi,_,q,.inr ⟨b,t⟩⟩⟩,_,
    t.word v v' (unchanged v.finish) (r₀.single _) ?_⟩
  intro a b z u
  exact r₀.full l (r₀.ord.1 _ n _ (frm.prior _ _ _
    ⟨_,q,_,_,u,(v.limits u).2.1,.inr rfl⟩).2)

omit fire in
theorem HotColumn.unique (l : Le k a) (p : HotColumn f l₀ c h x k i v)
    (q : HotColumn f l₀ c h x k i w) : v = w := by
  rcases p with ⟨e,p⟩|⟨b,p⟩ <;> rcases q with ⟨e',q⟩|⟨b',q⟩
  · exact frm.full.single p q
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases p with ⟨m,t⟩|⟨m,_,u,t⟩ <;> rcases q with ⟨n,r⟩|⟨n,_,u',r⟩
  · exact t.unique s r₀ l r
  · exact (n m).elim
  · exact (m n).elim
  obtain rfl := frm.full.single u u'
  rcases t with ⟨p,t⟩|⟨p,t⟩ <;> rcases r with ⟨q,r⟩|⟨q,r⟩
  · exact t.unique s (l.ord r₀.count) r
  · exact (q p).elim
  · exact (p q).elim
  exact moved_unique t r

#print axioms Firing.build
#print axioms HotColumn.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
