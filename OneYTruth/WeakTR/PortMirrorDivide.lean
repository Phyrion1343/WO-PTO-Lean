import OneYTruth.WeakTR.PortMirrorPay

/-! Sibling splitting preserves marks, host edges and all old names. -/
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

section
variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

variable {host : Obj A}
variable (src : Frame u p₀ f l₀) (raw : Frame u' p₁ f' l₁)
    (col : Mirrored D lib base host u p₀ f l₀ u' p₁ f' l₁)
include src raw col

theorem Mirrored.sibling_match (l : SiblingWords f g h e W₀)
    (r : SiblingWords f' g' h' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (n : lookup W₁ w z) :
    ∃ c, Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨k,i,j,p,q,b⟩ := a₀
  obtain ⟨t,pi,_⟩ := sm.coordinates p
  obtain ⟨_,pj,_⟩ := lg.coordinates q
  obtain ⟨_,x⟩ := src.word pi
  obtain ⟨_,x'⟩ := raw.word pj
  obtain ⟨_,_,f₁⟩ := src.words.2 _ _ x
  obtain ⟨_,_,f₂⟩ := raw.words.2 _ _ x'
  obtain ⟨_,u₀,_,y₀⟩ := l.change s src sm (sm.origin s p) x f₁
  obtain ⟨_,u₁,_,y₁⟩ := r.change s raw lg (lg.origin s q) x' f₂
  obtain rfl := Exact.single l (sibling_maps s src sm) m u₀
  obtain rfl := Exact.single r (sibling_maps s raw lg) n u₁
  exact col.shift s sm lg win src raw (.inl pi) (.inl pj) t b x x' y₀ y₁

theorem Mirrored.sibling_data (data₁ : SiblingData l₁ g' x' m e' l₃) (same : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z) :
    ∃ l, SiblingData l₀ g x m e l ∧ ∀ v w z, Twin D g g' v w → lookup l v z → lookup l₃ w z := by
  obtain ⟨l,p,q⟩ := Twin.pull_data s sm lg win data₁
  refine ⟨_,⟨p,?_⟩,fun _ _ _ a => (q _ _ _ a).mp⟩
  intro v z a
  obtain ⟨w,b⟩ := Twin.all sm lg win _ (p.domain a)
  have y := (q _ _ _ b).mp a
  obtain ⟨k,i,j,t,r,c⟩ := b
  obtain ⟨_,_,h,l⟩ := data₁.label s lg (lg.origin s r) y
  obtain ⟨_,d⟩ := col.kind src.tables raw c ⟨_,h⟩
  have n := (sm.coordinates t).2.1
  refine ⟨_,_,_,_,t,d,?_⟩
  rcases l with ⟨v,rfl⟩|⟨rfl,v,m₀,rfl⟩
  · obtain ⟨_,rfl⟩ := pair_split (raw.data.single h (same _ _ _ c d))
    exact .inl ⟨fun eq => v (win.single (eq ▸ c) win.cut),rfl⟩
  exact .inr ⟨win.injective sm c win.cut n sm.first,_,m₀,rfl⟩

end

variable (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
include sf last₀ pack src raw

variable (prefix₀ : Le u e) (host₀ : mem v u) (tip₀ : Bare e p₁ l₁ z)
    {o : Obj A} (free₀ : o ≠ tag₁ A)
include prefix₀ host₀ tip₀ free₀

omit tip₀ last₀ in
theorem Mirrored.divide
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (cut : D x x') (q : Divide e p₁ f' l₁ x' m a y) (J : Class₂ A) (t : Obj A) :
    MirrorStep lib base (RunMove J o t) u v p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  obtain ⟨ex,_,g₁,_,_,_,_,_,rfl,b,edges,wd,lab⟩ := q
  have lg := (packed_iff s).mp b
  have c := pack.exposed s sf cut src raw prefix₀ host₀ ex
  obtain ⟨_,g₀,e₀,l⟩ := layout s src.size lg.copies (sf.into cut).1
  obtain ⟨_,sm⟩ := l.addresses s
  have win := sf.whole cut
  obtain ⟨L₀,h,k⟩ := pack.sibling_data s sm lg win src raw lab (fun _ _ _ a b => pack.label a b)
  obtain ⟨P₀,ed⟩ := sibling_edges s src sm cl nums
  obtain ⟨F₀,w⟩ := sibling_words s src sm
  have view := sibling_frame s src c sm w h ed
  have step : Divide d p₀ f l₀ x m a (Diagram e₀ P₀ F₀ L₀) :=
    ⟨c,_,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,ed,w,h⟩
  have upper := sf.above cut (prefix₀.ord raw.tree.ord) raw.tree.ord
  have sf' := Twin.suffix s sm lg win upper (fun _ _ t => sf.lower t) (by
    intro j n
    rcases sf.cover j n with q|⟨i,p⟩
    · exact .inl q
    exact .inr ⟨_,(sf.into p).1,p⟩)
  have r := sibling_prefix s raw lg edges wd lab
  have h₀ := member_ord raw.tree.ord (sf.into cut).2
  have hook := Twin.mirror_siblings s sm lg win src raw pack (upper.down h₀ host₀) ed edges
  exact ⟨_,_,_,_,_,rfl,Twin.limit s lg upper,r.replaced_before upper h₀ host₀,
    ⟨_,_,_,_,_,rfl,view,sf'.mirror hook host₀ (prefix₀.ord raw.tree.ord) k
      (fun _ _ _ _ a b c => pack.sibling_match s sm lg win src raw w wd a b c),sf'⟩,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr view,src,
      .inl ⟨_,_,_,fun n => (free₀ n.1).elim,step⟩⟩⟩

#print axioms Mirrored.divide

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
