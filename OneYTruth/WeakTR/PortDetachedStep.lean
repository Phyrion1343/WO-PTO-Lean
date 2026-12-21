import OneYTruth.WeakTR.PortAtSource

/-! When there is no host use the left summand. Otherwise register the isolated test at the host. -/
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
variable (bk : Directory s a J) (ba : mem b a) (width₀ : WordAt b d r b)
    (seal₀ : Sealed t d r b w) (length₀ : Word (zero A) b w)
    (ih : Accepted (Endorsed J) t d r b)
include bk ba width₀ seal₀ length₀ ih
variable (pr : Projection (Test J d) D scene g h top d' p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (Test J d) K scene base g k top h c)
    (fr : Frozen (Test J d) (prior J d) d scene top good lib)
    (cm : CommonRoot f w)
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
    (tgt : Framed y) (iy : mem y scene) (bad : Bad (Test J d) y)
include pr book fr cm inside lab tgt iy bad

theorem Projection.detached_step
    (last₀ : D u v) (tip₀ : Bare e p₁ l₁ v)
    (ly : Labelled y) (nl : ∀ i x, ¬ Link f' i v x)
    (q : Act (prior J d) (tag₀ A) d p₁ f' l₁ v y) :
    ∃ z x, Bad (Test J d) z ∧ mem z scene ∧ Labelled z ∧
      Project (Test J d) scene g h top z x ∧
        SimplePlay (prior J d) d (Diagram d' p₀ f l₀) x := by
  obtain ⟨_,_,_,_,_,l,_,_,t,r⟩ := q
  obtain rfl := pr.issuer last₀ cm seal₀.noReal nl l
  obtain ⟨b,k₀,det⟩ := direct_issue s bk ba width₀ seal₀ length₀ ih pr.raw l t r
  by_cases root : RootAt p₁ v
  · obtain ⟨_,del,f⟩ := pr.raw.erase s tip₀.1.1
    have sum := det.sum s root b tgt del f
    have z := Classical.byContradiction (fun n => sum.stops s (bk.prior s d) (tag₀₁ A) n k₀ bad)
    obtain ⟨_,_,m,n⟩ := state_data fr.closed inside
    obtain ⟨_,q,f',p⟩ := pr.delete s last₀ tip₀ del
    exact ⟨_,_,z,del.in_scene s fr.closed fr.numbers pr.raw tip₀.1.1 m n,
      del.labelled (Labelled.unpack.mp lab) tip₀.1.1 pr.raw.tree.ord,p,
      RunMove.unpack.mpr ⟨f',pr.vis,.inr ⟨_,pr.bare s last₀ tip₀,fun n => tag₁₂ A n.1.symm,
        .inl (.inl q)⟩⟩⟩
  obtain ⟨_,edge⟩ : ∃ z, lookup p₁ v z := Classical.byContradiction fun k =>
    root fun _ q => k ⟨_,q⟩
  obtain ⟨_,p,q⟩ := pr.direct_charge s book (scene_marked fr inside lab).2.1
    fr.closed fr.numbers last₀ tip₀ edge nl tgt iy b k₀ det (prior J d) d
  exact ⟨_,_,bad,iy,ly,p,q⟩

#print axioms Projection.detached_step
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
