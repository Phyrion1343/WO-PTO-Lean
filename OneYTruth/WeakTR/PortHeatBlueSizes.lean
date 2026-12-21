import OneYTruth.WeakTR.PortHeatBlueLength

/-! Verification of all three visible length clauses after a blue or foreign heat. -/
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

variable (tab : Reticket F f l₀ r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap)
include tab
variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (new : TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap)
    (sh : Burn e p₁ f' l₁ v x' r' c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u) (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (plan : Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀)
include dv nr

include bank₀ next₀ cut sh pivot hs₀ plan new rs₀ tgt
theorem Burn.blue_sizes :
    RowSizes (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ l₃ := by
  rintro i w ⟨k,j,y,q,p,t⟩ ord
  have v := sh.map.origin s q
  have raw := hot.map.origin s p
  have o := (hot.ord_copy s raw).mp ord
  obtain ⟨red₀,h,g⟩ := dv.sizes t o
  have hy := hs₀.at_image s hot.map raw
  have ry := rs₀.at_image s hot.map raw
  unfold Blue at h ⊢
  simp_rw [hy,ry,kind_image s sh.map sh.lab v,kind_image s hot.map hot.lab raw]
  by_cases cy : Cone f l₀ r x y
  case neg =>
    obtain ⟨a,b⟩ := hot.off_sizes s sh dv cut nr pivot bank₀ next₀ raw v t o cy
    simp_rw [b]
    refine ⟨red₀,?_,fun no => ⟨(g no).1,fun _ z => (g no).2 _ ((a _).mp z)⟩⟩
    intro blue
    refine ⟨(h blue).1,?_⟩
    intro i j sz c
    obtain ⟨_,src,pos⟩ := (hot.src.points _ (hot.member raw)).positive
    obtain rfl := src.unique hot.src.words ((a _).mp sz)
    exact (h blue).2 _ _ src ((hot.coord_same s tab dv.rows dv.bill bank₀ raw blue.1
      (.inr ⟨cy,rfl⟩) (SizeAt.place sz ⟨pos,.inr rfl⟩) (.inl cy)).mp c)
  have clean := dv.cone_clean s hot.fire nr (hot.member raw) cy
  obtain ⟨_,_,sz,sv,end₀⟩ := hot.cone_end s tab hs₀ new sh dv cut nr pivot bank₀ next₀ plan
    raw v t cy
  refine ⟨fun m => (clean m).elim,?_,?_⟩
  · intro blue
    refine ⟨(h blue).1,?_⟩
    intro a r sz' u
    obtain rfl := sz.unique tgt.words sz'
    obtain ⟨_,sz₁,l⟩ := (tgt.points _ (hot.map.bound s raw)).positive
    obtain rfl := sz₁.unique tgt.words sz
    obtain rfl := new.1.single (hy.mpr blue.1) (SizeAt.place sz ⟨l,.inr rfl⟩)
      bank₀.base ((Endpoint.local_iff (hy.mpr blue.1)).mp end₀) u
    exact sv
  intro no
  refine ⟨(g no).1,?_⟩
  intro i a
  obtain rfl := sz.unique tgt.words a
  exact (Endpoint.away (fun m => no (hy.mp m))).mp end₀ ▸ sv

#print axioms Burn.blue_sizes

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
