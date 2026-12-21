import OneYTruth.WeakTR.PortMirrorShift

/-! Seams in an issued body use the live payer at the retained cut. -/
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


variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win
variable {host : Obj A} (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
include src raw col

variable (end₀ : D u u') (ord₀ : IsOrd base)
include end₀ ord₀

theorem Mirrored.seam (q : Le k a) (cut : CutAt f u x c m)
    (p : SeamWord f h x u k m y) (r : SeamWord f' h' x' u' k m y') :
    ∃ j, Word (zero A) j y ∧ Word (zero A) j y' ∧ Reflects (Twin D g g') lib base y y' := by
  obtain ⟨_,_,_,_,c₀,t,w,l₀',r₁,l⟩ := p
  obtain ⟨_,_,_,_,c',t',w',_,r₂,l'⟩ := r
  obtain ⟨_,v,v',old⟩ := col.original s sm lg win src (.inl sm.first) win.cut c₀ c'
  obtain rfl := word_length w v
  obtain rfl := word_length w' v'
  obtain ⟨_,_,h₀⟩ := src.words.2 _ _ t
  have addr := (Link.address src.words t).mp (cut.2.2 _ ⟨cut.1,.inr rfl⟩)
  obtain ⟨_,_,part⟩ := id addr
  have len : Le m _ := .inl ((h₀.span part).2.down h₀.finish cut.1)
  obtain ⟨u₀,u₁,d₀'⟩ := col.motion s sm lg win src raw (.inr rfl) (.inr rfl)
    q end₀ t t' (unchanged h₀.finish) (fun _ _ _ _ _ _ _ => rfl) h₀
    (fun x y => Defined.arithmetic s (x.eq y)) r₁ r₂
  refine ⟨_,l.ends s u₀ v len l₀',l'.ends s u₁ v' len l₀',
    Reflects.splice d₀' old u₀ u₁ v v' ord₀ len l l' ?_⟩
  intro pos
  obtain ⟨_,a₀⟩ := src.initial s t _ _ _ addr ⟨pos,.inl cut.1⟩
  have n := (src.prior _ _ _ ⟨_,t,a₀⟩).2
  obtain ⟨_,im⟩ := sm.full q n
  have j₀ := (r₁.address h₀ (CutsMap.still (unchanged h₀.finish) h₀.finish
    ⟨pos,len⟩ (fun _ _ => rfl)) (unchanged h₀.finish)).mpr ⟨_,a₀,im⟩
  obtain ⟨_,a₁,a₂⟩ := Reflects.send d₀' j₀
  exact ⟨_,a₂,AddressMap.off s lg (col.above lg win) col.off a₁⟩

theorem Mirrored.column (q : Le k a) (p : D i j) (m : mem i u)
    (r : ListAt f u x c a t) (z₀' : Column f h t x u k i y)
    (z₁' : Column f' h' t x' u' k j y') : ∃ c, Word (zero A) c y ∧ Word (zero A) c y' ∧ Reflects (Twin D g g') lib base y y' := by
  rcases z₀' with ⟨e,l⟩|⟨b,l⟩ <;> rcases z₁' with ⟨e',l'⟩|⟨b',l'⟩
  · exact col.original s sm lg win src (.inl m) p l l'
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases l with ⟨e,_,w,y⟩|⟨e,_,_,w,c,v⟩ <;> rcases l' with ⟨a,_,t,z⟩|⟨a,_,_,t,h,d⟩
  · exact col.shift s sm lg win src raw (.inl m) (.inl (win.into p m)) q p w t y z
  · subst j
    exact (e (win.injective sm p win.cut m sm.first)).elim
  · subst i
    exact (a (win.single p win.cut)).elim
  obtain rfl := before_eq w t
  obtain rfl := r.2.2.2 c h
  exact col.seam s sm lg win src raw end₀ ord₀ (.inl (q.down sm.count w.1)) (r.at_index c).2 v d

theorem Mirrored.built (r : ListAt f u x c a t) (l : Builds f g h t x u e W₀)
    (b : Builds f' g' h' t x' u' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (q : lookup W₁ w z) :
    ∃ c, Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨_,_,_,p,q',t⟩ := a₀
  have h := sm.coordinates p
  exact col.column s sm lg win src raw end₀ ord₀ h.1 t h.2.1 r
    ((assembled sm l p).mp m) ((assembled lg b q').mp q)

#print axioms Mirrored.built
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
