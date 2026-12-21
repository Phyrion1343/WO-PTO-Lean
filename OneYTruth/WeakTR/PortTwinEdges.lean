import OneYTruth.WeakTR.PortTwinSeams

/-! Parent edges across copies. A seam parent comes from the preceding copy of the old final column's bottom parent. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.preimage (p : D i j) (m : mem i u) (t : lookup g' (pair k j) w) :
    ∃ v, lookup g (pair k i) v ∧ Twin D g g' v w := by
  have q := lg.coordinates t
  obtain ⟨_,l,_⟩ := sm.total q.1 m (q.2.2.imp_right (win.le sm p m).mpr)
  exact ⟨_,l,_,_,_,l,t,p⟩

omit lg in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.image (p : D i j) (t : lookup g (pair k i) v) (b : Twin D g g' v w) :
    lookup g' (pair k j) w := by
  obtain ⟨_,_,_,l,r,q⟩ := b
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order t l)
  exact win.single q p ▸ r

omit win in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.labels (h : ∀ i j z, D i j → lookup l₀ i z → lookup l₁ j z)
    (k : Labels l₀ g e l₂) (l : Labels l₁ g' e' l₃)
    (m : Twin D g g' v w) (t : lookup l₂ v z) : lookup l₃ w z := by
  obtain ⟨_,_,_,c,b,y⟩ := m
  exact (label_at lg l b).mpr (h _ _ _ y ((label_at sm k c).mp t))

variable (sp : Spine D d p₀ d' p₁) (vis : Preorder (lookup p₀) d)
    (end₀ : D u u')
include sp vis end₀

theorem Twin.bottom (pv : Edges p₀ g x u p₂) (pw : Edges p₁ g' x' u' p₃) :
    Spine (Twin D g g') e p₂ e' p₃ := by
  refine ⟨twin_low s win.low _ _,Twin.single sm lg win,fun v => Twin.ends sm lg v,
    Twin.all sm lg win,fun a b => Twin.lt sm lg win a b,?_⟩
  rintro v w z ⟨k,i,j,t,r,p⟩
  rw [Encodes.eq pv,Encodes.eq pw]
  have eq : i = x ↔ j = x' :=
    ⟨by rintro rfl; exact sp.single p win.cut,by rintro rfl; exact sp.inj vis.ord p win.cut⟩
  have a := (sm.coordinates t).2.1
  constructor
  · rintro ⟨_,_,l,b⟩
    obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order r l)
    rcases b with ⟨q,_,m,y⟩|⟨q,_,_,next,m,y⟩
    · obtain ⟨_,h,b⟩ := (sp.parent p).mp m
      obtain ⟨_,z₀,g⟩ := Twin.preimage sm lg win b
        (sm.ord.1 _ a _ (vis.back (sp.ends p).1 h)) y
      exact ⟨_,⟨_,_,t,.inl ⟨q.imp_right (mt eq.mp),_,h,z₀⟩⟩,g⟩
    obtain ⟨_,h,b⟩ := (sp.parent end₀).mp m
    obtain ⟨_,z₀,g⟩ := Twin.preimage sm lg win b (vis.back (sp.ends end₀).1 h) y
    exact ⟨_,⟨_,_,t,.inr ⟨eq.mpr q,_,_,next,h,z₀⟩⟩,g⟩
  rintro ⟨_,⟨_,_,l,b⟩,m⟩
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order t l)
  refine ⟨_,_,r,?_⟩
  rcases b with ⟨q,_,h,y⟩|⟨q,_,_,next,h,y⟩
  · obtain ⟨_,l⟩ := win.all _ (sm.coordinates y).2.1
    exact .inl ⟨q.imp_right (mt eq.mpr),_,(sp.parent p).mpr ⟨_,h,l⟩,Twin.image sm win l y m⟩
  obtain ⟨_,l⟩ := win.all _ (sm.coordinates y).2.1
  exact .inr ⟨eq.mp q,_,_,next,(sp.parent end₀).mpr ⟨_,h,l⟩,Twin.image sm win l y m⟩

#print axioms Twin.bottom

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
