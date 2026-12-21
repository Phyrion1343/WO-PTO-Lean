import OneYTruth.WeakTR.PortSingleLevel

/-! Physical row lookup, ancestry and heat closure for the one-group diagram. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

section
omit s [Nonempty R] [Nonempty O]

theorem Matches.stats (p : D i x) : ∃ a v, Stats ht₀ A M ι₀ x a v := by
  obtain ⟨_,_,_,_,_,h,_⟩ := mt₀.rows p
  exact ⟨_,_,h⟩

theorem Matches.leg (t : D i x) (g : D j y) (p : Level a r) (o : IsOrd r) :
    Leg M ι₀ a x y ↔ Link f r i j := by
  constructor
  · intro h
    obtain ⟨_,c,_,q,b,st,_,rows⟩ := mt₀.rows t
    have lt := (h.bounds ht₀ (mt₀.ends t).2.2 st).2
    have lim : Le r c := by
      rcases p.2 with l|⟨rfl,rfl⟩
      · exact Prices.later_le l b.finish lt o
      exact .inl lt
    obtain ⟨_,_,_,k⟩ := b.reads r ⟨(p.inside o).down o p.1,lim⟩
    rcases rows _ _ ⟨_,_,k⟩ with ⟨_,e,_⟩|⟨_,_,_,rfl,g',m,e⟩
    · rw [e] at lt
      exact (opposite (member_ord (numeral_ord _ _) lt) (first_le (member_ord (numeral_ord _ _) lt) p.1) lt).elim
    obtain rfl := p.unique m o
    obtain rfl := h.unique ht₀ e
    obtain rfl := mt₀.inj g g'
    exact ⟨_,q,_,_,k⟩
  intro h
  obtain ⟨_,_,v,l,w⟩ := mt₀.at_real t h
  obtain rfl := p.unique l o
  exact mt₀.single v g ▸ w
end

omit s [Nonempty R] [Nonempty O] in
theorem Matches.higher (n : mem i d) (a : lookup f i w) (h : AtPos w j z)
    (l : mem (tag₁ A) j) : ∃ y, z = Addr y := by
  obtain ⟨_,p⟩ := mt₀.all _ n
  obtain ⟨_,_,_,u,_,_,_,v⟩ := mt₀.rows p
  obtain rfl := mt₀.frm.full.single a u
  rcases v _ _ h with ⟨_,_,rfl,_⟩|⟨y,_,_,q,_⟩
  · exact (SetTree.irrefl _ l).elim
  exact ⟨_,q⟩

theorem Matches.closed_cone (h : HeightAt f x c) (big : mem (tag₁ A) c) :
    HeatOK f l₀ c x := by
  have src := mt₀.frm
  have pos := h.1.1 _ big _ (z_one A)
  constructor
  · intro i u
    refine ⟨mt₀.ordinary u.1,?_⟩
    intro _ w j z a t l
    have n := src.full.domain a
    obtain ⟨_,_,wd⟩ := src.words.2 _ _ a
    obtain ⟨a',b',k⟩ := t
    have oj := Le.ord (wd.span k).2 wd.finish
    obtain ⟨y,rfl⟩ := mt₀.higher n a ⟨_,_,k⟩ (Le.down l oj big)
    have e : Link f j i y := ⟨_,a,_,_,k⟩
    exact ⟨_,rfl,src.targets.target e,trace_to_top s src n (lower_path src pos l e) u.2 h⟩
  intro i j y o l e q
  exact ⟨o,(lower_path src pos l e).trans q.2⟩

omit s [Nonempty R] [Nonempty O] in
theorem Matches.owner_height (h : HeightAt f j c) : mem (tag₁ A) c := by
  obtain ⟨o,_,z,l⟩ := h
  have nj := mt₀.frm.full.domain z.choose_spec.1
  obtain ⟨_,z',p⟩ := (mt₀.frm.points _ nj).positive
  obtain rfl := z.unique mt₀.frm.words z'
  exact Le.up (first_le (member_ord o l.1) p) o l.1

theorem Matches.carrier (t : Bare d p₀ l₀ u) (p : Chip l₀ u) :
    ∃ x c, Firing d p₀ f l₀ u x c ∧ SizeAt f u c ∧ Owned f u x c := by
  obtain ⟨x,c,a,h,m,w⟩ := mt₀.frm.chip t.1.1 p
  exact ⟨_,_,⟨t,a,h,mt₀.closed_cone s h (mt₀.owner_height h)⟩,m,w⟩


omit s [Nonempty R] [Nonempty O] in
theorem Matches.tip (q : D i x) (a : SizeAt f i r) :
    ∃ v, Stats ht₀ A M ι₀ x r v ∧ TopTag l₀ i v := by
  obtain ⟨_,_,_,p,t,h,k,_⟩ := mt₀.rows q
  obtain rfl := a.unique mt₀.frm.words ⟨_,p,t⟩
  exact ⟨_,h,k⟩


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
