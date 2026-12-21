import OneYTruth.WeakTR.PortTreeRoot

/-! Sleeping packets §3.2. Termination of the exterior tree and the locked game. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MarkedBy.lift_bound (p : MarkedBy d l₀ c) (o : IsOrd a) (h : mem c a) :
    MarkedBy d l₀ a :=
  ⟨o,o.1 _ h _ p.2.1,fun _ _ n k => o.1 _ h _ (p.2.2 _ _ n k)⟩

theorem terminate (p : MarkedBy d l₀ c) (src : Frame d p₀ f l₀) (r : SmallTree d p₀) :
    ¬Bad (StaticRun c) (Diagram d p₀ f l₀) := by
  intro bad
  obtain ⟨a,oa,ha⟩ := ordinal_next p.1
  obtain ⟨U,T,pl⟩ := plan s oa 2
  have ot : IsOrd T := by
    cases pl with
    | rise _ _ scale => exact scale.ord
  have initial : Eligible a (Diagram d p₀ f l₀) :=
    ⟨BoundedMarks.unpack.mpr (MarkedBy.lift_bound p oa ha.1),_,_,_,_,rfl,src,r⟩
  have wide : Bad (StaticRun a) (Diagram d p₀ f l₀) := by
    refine bad.mono ?_
    rintro _ _ ⟨h,_,_,_,_,rfl,m⟩
    exact ⟨h,BoundedMarks.unpack.mpr (MarkedBy.lift_bound m oa ha.1)⟩
  refine no_bad s (J:=StaticRun a) (S:=Eligible a) (D:=RootPrice U)
    (staticRun_low s a) (fun x => eligible_low s (.const _ _) x)
    (fun x y => rootPrice_low s pl x y) initial ?_ ?_ wide
  · rintro _ ⟨m,_,_,_,_,rfl,frm,k⟩ _
    have u := BoundedMarks.unpack.mp m
    obtain ⟨_,z⟩ := pl.price s frm u k.1
    exact ⟨_,⟨_,_,_,_,rfl,z⟩,member_ord ot ((pl.valid s frm u).small k.1 z)⟩
  rintro _ _ ⟨m,_,_,_,_,rfl,frm,k⟩ bad' ⟨_,_,_,_,eq,p₀'⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,⟨step,u⟩,next⟩ := bad'.move s
  obtain ⟨v,_,t⟩ := StaticMove.unpack.mp step
  obtain ⟨_,_,_,_,_,rfl,rw₀⟩ := rewrite_of_turn s t
  have tgt := Framed.unpack.mp v
  have rr := rw₀.small s frm tgt k
  have h := BoundedMarks.unpack.mp u
  obtain ⟨y,q⟩ := pl.price s tgt h rr.1
  exact ⟨_,y,⟨u,_,_,_,_,rfl,tgt,rr⟩,next,⟨_,_,_,_,rfl,q⟩,
    pl.root_drop s frm (BoundedMarks.unpack.mp m) tgt h rw₀ k p₀' q⟩

theorem locked_good (bk : Directory s a J) (ba : mem base a) (one : mem (tag₁ A) a)
    (sv : SimpleRecord base (Diagram d p₀ f l₀)) (stars : Based (Diagram d p₀ f l₀))
    (calm : CalmState (Diagram d p₀ f l₀)) (sh : Shallow d p₀) :
    ¬Bad (LockedPlay J base) (Diagram d p₀ f l₀) := by
  intro bad
  obtain ⟨_,bounds,path⟩ := static_reduction s bk ba one sv stars calm bad
  have root := sv.1.rooted
  obtain ⟨_,_,_,_,_,eq,frm,w,_⟩ := sv.1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  exact terminate s (BoundedMarks.unpack.mp bounds) frm ⟨frm.full.domain w,root,sh⟩ path

#print axioms locked_good

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
