import OneYTruth.WeakTR.PortOneRoot

/-! The heated seam starts with a real address. Installation uses the first real address or a template address. -/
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

variable (pure : OneRoot f) (frm : Frame d p₀ f l₀)
include pure frm

theorem HotColumn.one (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h) (n : Le k a) (l : mem i u)
    (t₀ : lookup g (pair k i) v) (ne : v ≠ zero A)
    (y : HotColumn f l₀ c h x k i z) : RealFirst z := by
  rcases y with ⟨eq,p⟩|⟨_,⟨_,_,_,_,_,_,p,q⟩|⟨ne₀,_,q,⟨v,t⟩|⟨_,t⟩⟩⟩
  · subst k
    exact pure _ _ p (by rintro rfl; exact ne (r₀.pos.domain.single t₀ (r₀.initial s l)))
  · have pos := p.le.down p.ord ((fire.payment frm).pos frm.words).1
    exact ⟨_,_,_,(q _).mpr rfl,z_one _,first_le p.ord pos⟩
  · obtain ⟨_,_,_,_,_,_,_,m,_,j,r⟩ := t
    have i₀ := frm.full.domain q
    have y := v.height s frm fire i₀ ⟨_,q,m⟩
    obtain ⟨_,a⟩ := m.find (i:=c) y
    obtain ⟨_,rfl⟩ := v.real frm fire i₀ q _ _ a (.inr rfl)
    refine (frm.realFirst s q ⟨_,q,a⟩).heat m r ?_ ((heating_iff s).mp j)
    intro a b x h
    exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
      ⟨_,q,_,_,h,(m.limits h).2.1,.inr rfl⟩).2)
  have h : i ≠ zero A := by
    rintro rfl
    have l₀ := (r₀.coordinates t₀).2.2.resolve_right
      (fun u => ne₀ (u.resolve_left (SetTree.zero _ _)).symm)
    subst k
    exact ne (r₀.pos.domain.single t₀ (r₀.initial s l))
  obtain ⟨_,_,u⟩ := frm.words.2 _ _ q
  refine (pure _ _ q h).transport u ?_ t
  intro a b y m
  exact r₀.full n (r₀.ord.1 _ l _ (frm.prior _ _ _
    ⟨_,q,_,_,m,(u.limits m).2.1,.inr rfl⟩).2)

theorem Act.one {o : Obj A} (awake : o ≠ tag₀ A) (r : Act J o a p₀ f l₀ u z) :
    Focused z := by
  obtain ⟨v,_,_,_,_,x,_,j,l,_,_,_,_,_,_,_,_,_,_,_,q,t,h,rfl,_,_,y⟩ := r
  obtain ⟨_,_,link⟩ := v.resolve_left awake
  obtain rfl := frm.full.single h x
  obtain ⟨_,_,b⟩ := frm.words.2 _ _ h
  have lim := Le.down (l.position b).2 b.finish l.bound
  apply Focused.unpack.mpr
  intro i z p ne
  rcases ((Exact.get y).mp p).2 with ⟨_,k⟩|⟨_,_,_,k,u⟩
  · exact pure _ _ k ne
  obtain ⟨_,_,m⟩ := q.2.2.1.words.2 _ _ k
  exact u.realFirst (graft_defined q (scale_iff.mp t) k) m b (.inl lim)
    (frm.realFirst s h link)


#print axioms HotColumn.one
#print axioms Act.one

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
