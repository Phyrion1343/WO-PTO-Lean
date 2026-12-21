import OneYTruth.WeakTR.PortHeatRedLinks

/-! All red columns keep the common padding bound. Blue columns in a red cone keep their old compressed length. -/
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
variable {t' : Obj A}
variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (book : Booked op b W₀ homes' tickets' Θ₀ cap)
    (sh : OrdinaryCopy e p₁ f' l₁ v x' bound c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (red : mem x reds) (ts : Times F c t')
    (data₀ : ScaleData F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀ i₀ z₀)
    (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include sh dv

omit sh dv tab in
theorem Burn.disjoint (rows : LocalRows b d f l₀ homes reds) (p : Image h k y w)
    (hy : ¬mem y homes) (hx : mem x homes) :
    y ≠ x ∧ ¬Cone f l₀ r x y := by
  exact ⟨by rintro rfl; exact hy hx,fun cy =>
    hy ((rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).mpr hx)⟩

include hs₀ rs₀ red rs in
theorem Burn.red_sizes :
    RowSizes (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ l₃ := by
  rintro i w ⟨k,j,y,q,p,t⟩ ord
  have v := sh.map.origin s q
  have raw := hot.map.origin s p
  have o := (hot.ord_copy s raw).mp ord
  obtain ⟨r,h,g⟩ := dv.sizes t o
  unfold Blue at h ⊢
  simp_rw [hs₀.at_image s hot.map raw,rs₀.at_image s hot.map raw,
    kind_image s sh.map sh.lab v,kind_image s hot.map hot.lab raw,sh.sizes s v]
  refine ⟨r,?_,?_⟩
  · intro blue
    refine ⟨(h blue).1,?_⟩
    intro a e sz c
    obtain ⟨_,s₀,_⟩ := (hot.src.points _ (hot.member raw)).positive
    have ne : y ≠ x := by rintro rfl; exact blue.2 red
    have eq := hot.red_shift s tab dv.rows dv.bill rs.coords red raw o ne s₀ sz
    exact (h blue).2 _ _ s₀ ((eq.2 blue.1 _).mp c)
  intro no
  obtain ⟨ne,off⟩ := hot.disjoint s dv.rows raw no (dv.rows.1 _ red)
  exact ⟨(g no).1,fun _ a => (g no).2 _
    ((hot.cold_size s raw (off_cone hot.src o off) ne).mp a)⟩

omit sh dv tab in
theorem Burn.local_tail (rows : LocalRows b d f l₀ homes reds)
    (p : Image h k y w) (hy : mem y homes) (l : lookup W₀ w w') (t : lookup f y z)
    (out₀ : Outside z') (at₀ : AtPos w' i z') :
    (k = zero A ∨ y ≠ x) ∧ AtPos z i z' := by
  have loc := hot.normal s p (rows.2.1 _ hy).2.1 (hot.pivot_high s rows p hy)
  have sz := ((loc.2.2 _ _ _ l at₀).resolve_left (fun ⟨_,e⟩ => out₀.ne _ e)).1
  by_cases cy : Cone f l₀ r x y
  case neg =>
    have ne : y ≠ x := by rintro rfl; exact cy hot.fire.root
    have cold := off_cone hot.src (.inl (rows.2.1 _ hy).2.1.1) cy
    exact ⟨.inr ne,Transport.outside (hot.cold s p t l cold ne) out₀ at₀⟩
  have br := hot.pivot_high s rows p hy cy
  by_cases ne : y = x
  · subst y
    rcases at_zero (hot.count p) with rfl|nk
    · obtain rfl := hot.tab.full.single l (hot.first_word s p t)
      exact ⟨.inl rfl,at₀⟩
    obtain ⟨_,m⟩ := plus s hot.ord (hot.count p)
    have lt := sum_lt s (hot.count p) (sum_zero s hot.ord) m nk
    have pl := (hot.head_place s p m).mpr ⟨hot.positive,lt⟩
    exact (opposite (member_ord hot.ord br) (pl.span hot.tab.words sz).2 br).elim
  have inter : Interior f l₀ r x y := ⟨cy,ne⟩
  obtain ⟨_,edge,_⟩ := inter.at_base s hot.src (hot.member p)
  obtain ⟨_,m⟩ := plus s hot.ord (hot.count p)
  have pl := (hot.raise_place s p (.inl inter) (.inl (ShiftRow.up s m hot.ord))).mpr
    (link_place edge)
  exact (opposite (member_ord hot.ord br)
    (m.le.chain (pl.span hot.tab.words sz).2 (member_ord hot.ord br)) br).elim

#print axioms Burn.red_sizes
#print axioms Burn.local_tail

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
