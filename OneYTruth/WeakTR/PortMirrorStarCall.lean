import OneYTruth.WeakTR.PortMirrorStar

/-! Use the original external answer and the B entry for exactly its retained interval. -/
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

variable {host l₄ : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
    (sf : Suffix D b d d') (end₀ : D u u') (lim : Le b d') (before : mem host b)
    (tip : Bare d' p₁ l₁ u') (root₀ : ¬ Kind l₁ (zero A) (normal A))
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
include src raw col sf end₀ lim before tip root₀ cl nums


theorem Mirrored.star_call (o : IsOrd base) (view : Framed y)
    (issuer : lookup f' u' h') (guard : Guards h') (read : MayRead f' l₁ u' j)
    (paid : External J h' j a x) (act : Install p₁ f' l₁ u' a x y)
    (fr : Frozen K J base scene top good key) (tab : Archive base good key lib)
    (inside : mem x scene) :
    MirrorStep lib base (Test J (tag₁ A)) b host p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  obtain ⟨r,p₄,W₂,l₄,g',e',_,p₃,W₁,l₃,rfl,tm,q,k,rfl,ed,lab,wd⟩ := act
  obtain rfl := raw.full.single issuer k
  have lg := scale_iff.mp q
  have tr := tm.2.2.1
  have t := Grafted.of_scale s lg tr.tree.ord (Framed.unpack.mp view) ed lab wd
  obtain ⟨h,l⟩ := src.word (col.ends end₀).1
  obtain ⟨_,a₀,a₁,rel⟩ := col.word end₀ l issuer
  obtain ⟨addr,m,_,_,p,seg⟩ := Reflects.external rel a₀ a₁ paid
  obtain ⟨v,rq,wa,cut,ak⟩ := seg.star o fr tab p addr paid inside
  have ma := wa.2.2.1.chain wa.2.2.2.1 wa.1
  have old := seg.shorten o ak cut ma
  obtain ⟨hw,new,word,seal₀,tmp,sub⟩ := wrapB s tm wa lib
  have ask : PrivateAt h j m (Diagram r p₄ new l₄) :=
    ⟨_,rq,_,.inr (.inr ⟨_,_,_,rfl,wa,_,_,_,_,_,_,rfl,rfl,tm,tmp,seal₀,word.finite,sub⟩)⟩
  have u₀ : Tender J base h' j a (Diagram r p₄ W₂ l₄) :=
    .inr ⟨p.2.2.chain seg.2.2.1 o,paid⟩
  have n : Le a _ := .inl (Le.down (u₀.position a₁).2 a₁.finish u₀.bound)
  refine col.call s src raw sf end₀ lim before tip root₀ cl nums t tmp l
    (Reflects.guards rel guard (src.initial s l)) read ask ?_ J
  intro g e sm _ i v w y z b₀ p r b₁
  obtain ⟨_,p',b₂⟩ := wd.at_offset s lg tr.tree.ord b₀ r
  obtain ⟨_,_,len⟩ := tr.words.2 _ _ p'
  have a := (at_zero (member_ord raw.tree.ord (col.ends end₀).2)).resolve_left
    (fun e => col.off end₀ e.symm)
  obtain ⟨_,_,_,h₀⟩ := col.join_old (K:=Offset g) (L:=Offset g') src end₀ (.inr rfl) end₀ l issuer
  exact ⟨_,Substitute.mirror s (offset_suffix s sm) t.suffix (t.suffix.away a)
    (fun _ _ _ x z => .inr ⟨_,x,z⟩) len (graft_defined tm sm p') (graft_defined tm lg p')
    h₀ o a₀ a₁ n old ma word seal₀ (sub _ _ _ p' p) b₁ b₂⟩

#print axioms Mirrored.star_call

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
