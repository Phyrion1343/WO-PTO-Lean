import OneYTruth.WeakTR.PortHeatRootEnd

/-! Every nonseam visible column in a red heat move copies its whole old word, with the addresses in the same copy. -/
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

include cut last₀ hs₀ tgt book red rs
theorem Burn.red_tile (posB : mem (zero A) b)
    (p : Image g k y w) (q : Image g' k y' w') (ord : Ordinary l₀ y)
    (t : D y' y) (plain : k = zero A ∨ y ≠ x) :
    Link W₁ j w' z' ↔ ∃ i z, Link W₀ i w z ∧ Position b homes' tickets' w i j ∧
      Twin D g' g z' z := by
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  have n := (hot.map.coordinates p).1
  have raw := hot.map.origin s p
  have e : k = zero A ∨ y' ≠ x' := plain.imp_right (fun h eq => h (sp.single t (eq.symm ▸ cut)))
  rw [sh.mirror s q e]
  have into {i y₀} (a : Link f i y y₀) : mem y₀ u :=
    hot.map.ord.1 _ (hot.map.coordinates p).2.1 _ (hot.src.prior _ _ _ a).2
  have open₀ {i y₀} (a : Link f i y y₀) : ∃ z, D z y₀ :=
    dv.audience.ordinary hot.src (hot.old (into a)) (hot.src.targets.target a)
  have root (a : y = x) (i z : Obj A) (hit : Link f i y z) : mem i r := by
    subst y
    exact ((height_place hot.fire.2.2.1 hot.src.words).mp (link_place hit)).2
  constructor
  · rintro ⟨_,l,u'⟩
    obtain ⟨i,z,a,b,u₀⟩ := (dv.links t ord).mp l
    obtain ⟨_,w₀⟩ := hot.map.full n (into a)
    have c := Twin.copy s sh.map hot.map win u₀ u' w₀
    by_cases eq : y = x
    · have lt := root eq i z a
      obtain rfl := plain.resolve_right (fun h => h eq)
      have e := (hot.first_mirror s raw _ _).mpr ⟨_,a,w₀⟩
      exact ⟨_,_,e,(hot.plain_position s tab dv.rows dv.bill hs₀ rs.coords raw
        (link_place e) (.inr lt)).mpr b,c⟩
    obtain ⟨_,a',b'⟩ := hot.red_back s tab dv.rows dv.bill hs₀ tgt rs.coords rs.tickets
      book red posB raw ord eq (link_place a) b
    exact ⟨_,_,(hot.route_link s raw ord eq a').mpr ⟨_,a,w₀⟩,b',c⟩
  rintro ⟨i,z,a,pos₀,c⟩
  have pull : ∃ i₀ z₀, Link f i₀ y z₀ ∧ Position b homes tickets y i₀ j ∧ Image h k z₀ z := by
    by_cases eq : y = x
    · obtain rfl := plain.resolve_right (fun h => h eq)
      obtain ⟨_,edge,a'⟩ := (hot.first_mirror s raw _ _).mp a
      exact ⟨_,_,edge,(hot.plain_position s tab dv.rows dv.bill hs₀ rs.coords raw
        (link_place a) (.inr (root eq _ _ edge))).mp pos₀,a'⟩
    obtain ⟨_,_,rt,edge,q⟩ := (hot.origins s raw ord a).resolve_right (fun h => eq h.1)
    exact ⟨_,_,edge,hot.red_project s tab dv.rows dv.bill hs₀ tgt rs.coords rs.tickets
      book red posB raw ord eq rt (link_place a) pos₀,q⟩
  obtain ⟨_,_,edge,pos,a'⟩ := pull
  obtain ⟨_,d⟩ := open₀ edge
  exact ⟨_,(dv.links t ord).mpr ⟨_,_,edge,pos,d⟩,
    Twin.reverse s sh.map hot.map win d a' c ((sp.lt d last₀).mpr (into edge))⟩

#print axioms Burn.red_tile

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
