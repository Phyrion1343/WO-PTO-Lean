import OneYTruth.WeakTR.PortPruneDisplay

/-! At a locked first port the same reset is legal, even for a length-one owner displayed as solid. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

omit pos in
theorem Display.low_read (p : D v u) (q : MayRead f l₀ u j) (l : Le j b)
    (link : Link f j u x) : MayRead f' l₁ v j := by
  have ord : Ordinary l₀ u := q.imp And.left And.left
  obtain ⟨red,blue,away⟩ := dv.sizes p ord
  by_cases a : mem u homes
  · have k := (dv.rows.2.1 _ a).2.1.1
    by_cases h : mem u reds
    · have big := l.chain (Or.inl ((rs.ord s).1 _ rs.above _ rs.coords.start)) (rs.ord s)
      exact .inr ⟨(red h).1,_,(red h).2,(link_place link).pos dv.raw.words,big⟩
    have z := blue ⟨a,h⟩
    rcases q with ⟨_,m⟩|⟨w,_⟩
    · exact .inl ⟨z.1,z.2 _ _ m (.inl ⟨l,rfl⟩)⟩
    exact (tag₀₁ A (pair_split (k.unique dv.raw.data.single w)).2).elim
  obtain ⟨t,y⟩ := away a
  rcases q with ⟨k,h⟩|⟨k,_,h,r⟩
  · exact .inl ⟨t _ k,y _ h⟩
  exact .inr ⟨t _ k,_,y _ h,r⟩

omit rs pos in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Display.exit (p : D v u) (q : Kind l₀ u (exitT A)) (r : Link f (tag₁ A) u x) :
    ∃ j, D j x ∧ Kind l₁ v (exitT A) ∧ Link f' (tag₁ A) v j := by
  obtain ⟨_,_,_,_,y,t,k⟩ := dv.raw.exitT (dv.audience.spine.ends p).2 q
  obtain ⟨_,rfl⟩ := (k _ _).mp r
  obtain ⟨j,h⟩ := dv.audience.ordinary dv.raw
    (dv.raw.inside _ _ _ (dv.audience.spine.ends p).2 r) (.inl (ViaT.owner t))
  obtain ⟨g,_,m⟩ := dv.payload.2 p h t q
  exact ⟨_,h,g,(m _ _).mpr ⟨⟨z_one A,.inr rfl⟩,rfl⟩⟩

theorem Display.reset (p : D v u) (r : ResetAt (tag₁ A) f l₀ u) :
    ResetAt (tag₁ A) f' l₁ v := by
  obtain ⟨_,h,k⟩ := r.resolve_left (fun q => q.1 rfl)
  refine .inr ⟨rfl,?_⟩
  have fr := dv.visible s rs pos
  rcases h with q|⟨q,_⟩
  · have l := first_le rs.coords.base pos
    obtain ⟨j,t⟩ := dv.audience.first (dv.raw.inside _ _ _ (dv.audience.spine.ends p).2 k)
    obtain rfl := (dv.audience.is_zero fr dv.raw t).mpr rfl
    exact ⟨.inl (dv.low_read s rs p q l k),
      (dv.links p (q.imp And.left And.left)).mpr
        ⟨_,_,k,(Position.fixed rs.coords.base l).mpr rfl,t⟩⟩
  obtain ⟨_,t,g,m⟩ := dv.exit p q k
  obtain rfl := (dv.audience.is_zero fr dv.raw t).mpr rfl
  exact ⟨.inr ⟨g,rfl⟩,m⟩

#print axioms Display.reset

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
