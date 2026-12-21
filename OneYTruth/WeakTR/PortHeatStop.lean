import OneYTruth.WeakTR.PortHeatPeaks

/-! Positions and low endpoints after a heat move. A low chain reaching a copy of the root returns to copy zero. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Burn.earlier (p : Image h k y v) (tr : Trace (Link f i) y z) : mem z u :=
  tr.inside ((hot.map.eq _ _ _).mp p).2.1
    (fun _ _ a b => hot.map.ord.1 _ a _ (hot.src.prior _ _ _ b).2)

omit [Nonempty R] in
theorem Burn.ord_copy (p : Image h k y v) : Ordinary l₂ v ↔ Ordinary l₀ y :=
  or_congr (kind_image s hot.map hot.lab p) (kind_image s hot.map hot.lab p)

theorem Burn.route_place (p : Image h k y v) (ord : Ordinary l₀ y) (ne : y ≠ x)
    (route : RouteAt f l₀ r x y k i j) : HasPlace W₀ j v ↔ HasPlace f i y := by
  rcases route with ⟨h,q⟩|⟨n,rfl⟩
  · exact hot.raise_place s p (.inl ⟨h,ne⟩) q
  obtain ⟨_,w,_⟩ := (hot.src.points _ (hot.member p)).positive
  have u := (hot.cold_size s p (off_cone hot.src ord n) ne).mpr w
  exact ⟨fun h => SizeAt.place w (h.span hot.tab.words u),fun h => SizeAt.place u (h.span hot.src.words w)⟩

omit hot s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem height_place (a : HeightAt f x r) (src : HasWords f d) :
    HasPlace f i x ↔ mem (zero A) i ∧ mem i r := by
  obtain ⟨o,_,sz,l⟩ := a
  exact ⟨fun h => ⟨h.pos src,Le.up (h.span src sz).2 o l.1⟩,
    fun h => SizeAt.place sz ⟨h.1,l.2 _ h.2⟩⟩

theorem Burn.keep_place (p : Image h k y v) (ord : Ordinary l₀ y)
    (a : Retain f l₀ r x y k i j) : HasPlace W₀ j v ↔ HasPlace f i y := by
  by_cases ne : y = x
  · subst y
    have q := (a.resolve_right (fun t => t.1 hot.fire.root)).2
    obtain ⟨_,m⟩ := plus s hot.ord (hot.count p)
    have z : ShiftRow r k (zero A) (zero A) := .inl ⟨hot.positive,rfl⟩
    rw [hot.head_place s p m,height_place hot.fire.2.2.1 hot.src.words]
    exact and_congr (z.lt s (hot.count p) q) (q.lt s (hot.count p) (ShiftRow.up s m hot.ord))
  exact hot.route_place s p ord ne a.route

theorem Burn.stop (p : Image h k y v) (ord : Ordinary l₀ y)
    (rt : RouteAt f l₀ r x y k i i) (l : LowStop f i y) : LowStop W₀ i v := by
  obtain ⟨z,tr,no,pl⟩ := l
  obtain ⟨_,q⟩ := hot.map.full ((hot.map.eq _ _ _).mp p).1 (hot.earlier p tr)
  obtain ⟨t,oz,r₀⟩ := hot.path s p ord tr rt q
  by_cases eq : z = x
  · subst z
    obtain ⟨pos,ir⟩ := (height_place hot.fire.2.2.1 hot.src.words).mp pl
    have o := hot.map.original s hot.map.first
    have rest := hot.head_path s q o (at_zero (hot.count p)).symm (sum_zero s hot.ord) pos (.inl ir)
    refine ⟨_,t.trans rest,?_,(hot.head_place s o (sum_zero s hot.ord)).mpr ⟨pos,ir⟩⟩
    rintro w ⟨a,u,h⟩
    obtain ⟨_,b⟩ := hot.src.word (hot.member o)
    obtain rfl := hot.tab.full.single u (hot.fixed s o b (.inl rfl)).2
    exact no _ ⟨_,b,h⟩
  refine ⟨_,t,?_,(hot.route_place s q oz eq r₀).mpr pl⟩
  intro w e
  obtain ⟨_,a,_⟩ := (hot.route_link s q oz eq r₀).mp e
  exact no _ a

#print axioms Burn.stop

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
