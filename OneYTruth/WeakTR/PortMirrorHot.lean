import OneYTruth.WeakTR.PortMirrorSeam

/-! Heating preserves old segments and stretches only the real portion in a warm column. -/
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

omit src raw col in
theorem mirrored_hot_seam (pos : mem (zero A) c) (q : Le k a) (l : HotSeam c h x k y)
    (r : HotSeam c h' x' k z) :
    ∃ m, Word (zero A) m y ∧ Word (zero A) m z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨j,v,u₀,p,t,b₀,a₀⟩ := l
  obtain ⟨_,v',_,p',t',b₁,a₁⟩ := r
  obtain rfl := before_eq p p'
  obtain rfl := b₀.unique s (member_ord (q.ord sm.count) p.1) b₁
  obtain ⟨_,m,_,y₀⟩ := constant b₀.ord (b₀.le.down b₀.ord pos) (Addr v)
  obtain ⟨_,m',_,z₀⟩ := constant b₀.ord (b₀.le.down b₀.ord pos) (Addr v')
  obtain rfl := SetTree.ext (fun i => (y₀ i).trans (a₀ i).symm)
  obtain rfl := SetTree.ext (fun i => (z₀ i).trans (a₁ i).symm)
  refine ⟨_,m,m',?_⟩
  intro a b x t₀
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj ((a₀ _).mp t₀)
  exact .inl ⟨_,_,rfl,Twin.copy s sm lg win win.cut t t',fun _ l =>
    ⟨_,_,(a₁ _).mpr rfl,l⟩⟩

variable (fire : Firing d p₀ f l₀ u x c)
include fire

theorem Mirrored.raise_word (q : Le k a) (p : D i j) (warm : Warm f l₀ c x i) (m : mem i u)
    (l : lookup f i w) (r : lookup f' j w') (z₀' : HeatWord c h k w y)
    (z₁' : HeatWord c h' k w' z) :
    ∃ n, Word (zero A) n y ∧ Word (zero A) n z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨_,_,_,_,_,_,_,v,t,b₀,a₀⟩ := z₀'
  obtain ⟨_,_,g₁,t₁,_,_,_,v',t',b₁,a₁⟩ := z₁'
  obtain ⟨_,l₀',l₁',_⟩ := col.word p l r
  obtain rfl := word_length v l₀'
  obtain rfl := word_length v' l₁'
  obtain rfl := t.unique s (q.ord sm.count) t'
  have hot := (heating_iff s).mp b₁
  rw [Heating.equal s ((heating_iff s).mp b₀) hot] at a₀
  obtain ⟨_,_,u₀,v₀⟩ := hot.full hot.pivot.2 (.inr rfl)
  have cuts := (hot.embeds (.inr ⟨_,u₀,v₀⟩)).cutsMap s (raise_low s c g₁ t₁) hot.ord
  have free := warm.real src fire (col.ends p).1 l
  exact ⟨_,col.motion s sm lg win src raw (.inl m) (.inl (win.into p m)) q p l r
    cuts (RealAbove.still free v hot.pivot _ _) v (raise_low s c g₁ t₁) a₀ a₁⟩

theorem Mirrored.hot_column (q : Le k a) (p : D i j) (m : mem i u)
    (l : HotColumn f l₀ c h x k i y) (r : HotColumn f' l₁ c h' x' k j z) :
    ∃ m, Word (zero A) m y ∧ Word (zero A) m z ∧ Reflects (Twin D g g') lib base y z := by
  rcases l with ⟨e,l⟩|⟨b,l⟩ <;> rcases r with ⟨e',r⟩|⟨b',r⟩
  · exact col.original s sm lg win src (.inl m) p l r
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases l with ⟨i₀,l⟩|⟨i₀,_,w,l⟩ <;> rcases r with ⟨j₀,r⟩|⟨j₀,_,w',r⟩
  · exact mirrored_hot_seam s sm lg win (fire.payment src |>.pos src.words).1 q l r
  · subst i
    exact (j₀ (win.single p win.cut)).elim
  · subst j
    exact (i₀ (col.inj src.tables p win.cut)).elim
  have eq := col.warm s src raw (c:=c) p win.cut
  rcases l with ⟨u,l⟩|⟨u,l⟩ <;> rcases r with ⟨v,r⟩|⟨v,r⟩
  · exact col.raise_word s sm lg win src raw fire q p u m w w' l r
  · exact (v (eq.mp u)).elim
  · exact (u (eq.mpr v)).elim
  exact col.shift s sm lg win src raw (.inl m) (.inl (win.into p m)) q p w w' l r

theorem Mirrored.hot (l : HotWords f l₀ c g h x e W₀) (r : HotWords f' l₁ c g' h' x' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (n : lookup W₁ w z) :
    ∃ m, Word (zero A) m y ∧ Word (zero A) m z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨_,_,_,p,q,t⟩ := a₀
  have h := sm.coordinates p
  exact col.hot_column s sm lg win src raw fire h.1 t h.2.1
    ((l.get sm p).mp m) ((r.get lg q).mp n)

#print axioms Mirrored.hot
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
