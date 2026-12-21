import OneYTruth.WeakTR.PortHotClosed

/-! A heating move on the right side of a disjoint sum leaves the left side fixed. -/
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

theorem Frame.heat (src : Frame d p₀ f l₀)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (fire : Firing d p₀ f l₀ i x c) (l : mem a (omega A)) :
    ∃ e g h b q w z, AddressMap x i a b g e h ∧ Edges p₀ g x i q ∧
      HotWords f l₀ c g h x e w ∧ Labels l₀ g e z ∧ Tables e q w z := by
  have p := fire.payment src
  have n := (src.prior _ _ _ p).1
  obtain ⟨_,g₀,_,y⟩ := layout s ((omega_ord _).1 _ src.size _ n) l (src.prior _ _ _ p).2
  obtain ⟨_,r⟩ := y.addresses s
  obtain ⟨_,q,_⟩ := tree_graph s src.tree.low r cl nums
  obtain ⟨_,_,t⟩ := graph s (D:=DataAt l₀ g₀) (dataAt_rel s _ _)
    (finite_num s r.size) (dataMap r (src.data.restrict src.tree.ord n))
  obtain ⟨_,k⟩ := fire.graph s src r
  exact ⟨_,_,_,_,_,_,_,r,q,k,t,k.tables s src fire r q t⟩

variable {l₀' : Obj A}
variable (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (left : Frame u p₄ W₂ l₀') (lim : Le u e)
    (orig : Preserved p₄ W₂ l₀' u p₁ f' l₁)
include sep src raw left lim orig

variable (last₀ : D i z) (tip₀ : Bare e p₁ l₁ z)
include last₀ tip₀


omit lim in
theorem Separate.heat {o : Obj A} (free₀ : o ≠ tag₁ A)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (q : HeatStep e p₁ f' l₁ z x' c y) (out₀ : Framed y) (J : Class₂ A) (r : Obj A) :
    RightStep (RunMove J o r) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  obtain ⟨t,a,n,_,g',e',_,p₃,W₁,l₃,rfl,m₀,ed,wd,lab⟩ := q
  have lg := (packed_iff s).mp m₀
  have col := sep.columns src raw
  obtain ⟨x,p,cut⟩ := (col.links src raw last₀).mp (t.payment raw)
  have v := (sep.spine.ends last₀).1
  have w := (sep.spine.ends last₀).2
  have b := sep.bare s src raw last₀ tip₀
  have inj := fun i j k (a : D i k) (b : D j k) => sep.spine.inj src.tree.ord a b
  have fire := col.firing s src raw sep.spine.low inj last₀ cut b t
  obtain ⟨d',g,_,_,p₂,W₀,l₂,sm,q,k,m,tab⟩ := src.heat s cl nums fire lg.copies
  have t₁ := Framed.unpack.mp out₀
  have u₀ := sep.suffix.above cut left.tree.ord raw.tree.ord
  have u₁ := sep.suffix.above last₀ left.tree.ord raw.tree.ord
  have win := sep.spine.block src.tree.ord cut last₀
  have sf := Twin.suffix s sm lg win u₀ (fun _ _ q => sep.suffix.lower q) (by
    intro j n
    rcases sep.suffix.cover j (raw.tree.ord.1 _ w _ n) with q|⟨i,p⟩
    · exact .inl q
    exact .inr ⟨_,(sep.suffix.lt p last₀).mpr n,p⟩)
  have rel : Separate (Twin D g g') u d' p₂ W₀ l₂ e' p₃ W₁ l₃ :=
    ⟨sf,Twin.bottom s sm lg win sep.spine src.tree last₀ q ed,
      fun a b => Twin.labels sm lg (fun _ _ _ a b => sep.label a b) m lab a b,
      fun a b c => Twin.hot s sm lg win src raw col v w inj k wd a b c⟩
  have h := (rel.pull (fun _ _ l => k.closed s sm src v sf.total l)).frame s tab t₁
  refine ⟨_,RunMove.unpack.mpr ⟨Framed.unpack.mpr h,src,
    .inr ⟨_,b,fun l => free₀ l.1,.inl (.inr (.inr (.inl ⟨_,_,fire,_,n,
      _,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,q,k,m⟩)))⟩⟩,?_⟩
  have same := hot_preserved s lg raw.tree w ed wd lab
  refine rel.sum s left h t₁ (Twin.limit s lg u₀) ?_
  exact ⟨fun t => (same.parent (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.parent t),
    fun t => (same.word (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.word t),
    fun t => (same.label (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.label t)⟩


#print axioms Separate.heat

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
