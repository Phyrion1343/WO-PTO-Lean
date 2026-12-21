import OneYTruth.WeakTR.PortHeatBluePull

/-! Correspondence of the real edges outside the root column for blue and foreign heat. -/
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
include bank₀ next₀ hs₀ new plan tgt pivot

include sh cut last₀

theorem Burn.blue_tile (p : Image g k y w) (q : Image g' k y' w') (ord : Ordinary l₀ y)
    (t : D y' y) (ne : y ≠ x) :
    Link W₁ j w' z' ↔ ∃ i z, Link W₀ i w z ∧ Position b homes' tickets' w i j ∧
      Twin D g' g z' z := by
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  have n := (hot.map.coordinates p).1
  have raw := hot.map.origin s p
  have vis := sh.map.origin s q
  have ne' : y' ≠ x' := fun e => ne (sp.single t (e.symm ▸ cut))
  have cone := dv.exact_cone s hot.fire cut nr pivot bank₀ next₀ sh.src t
  have ord' : Ordinary l₁ y' := by
    obtain ⟨m,a,b⟩ := dv.sizes t ord
    by_cases red : mem y reds
    · exact .inr (m red).1
    by_cases hy : mem y homes
    · exact .inl (a ⟨hy,red⟩).1
    exact ord.imp ((b hy).1 _) ((b hy).1 _)
  have into {i y₀} (a : Link f i y y₀) : mem y₀ u :=
    hot.map.ord.1 _ (hot.map.coordinates p).2.1 _ (hot.src.prior _ _ _ a).2
  constructor
  · intro a
    obtain ⟨i',_,rt,e,b⟩ := (sh.origins s vis ord' a).resolve_right (fun h => ne' h.1)
    obtain ⟨_,_,edge,pos,u₁⟩ := (dv.links t ord).mp e
    obtain ⟨_,u₀⟩ := hot.map.full n (into edge)
    have cp := Twin.copy s sh.map hot.map win u₁ b u₀
    rcases rt with ⟨cy,l⟩|⟨off,rfl⟩
    · have h := cone.mp cy
      have eq := fun (a : i' = r') => hot.read_base s dv nr pivot bank₀ next₀ raw
        ⟨h,ne⟩ (link_place edge) (a ▸ pos)
      obtain ⟨_,m⟩ := Paired.raw s hot.ord (hot.count raw) hot.positive
        (edge.pos hot.src.words).2 eq l
      have newEdge := (hot.raise_link s raw (.inl ⟨h,ne⟩) m.slides.1).mpr ⟨_,edge,u₀⟩
      exact ⟨_,_,newEdge,hot.paired_push s tab hs₀ tgt new dv nr pivot bank₀ next₀ plan raw
        h (link_place edge) (link_place newEdge) m pos,cp⟩
    have ncy := fun h => off (cone.mpr h)
    have newEdge := (hot.mirror s raw (off_cone hot.src ord ncy) ne _ _).mpr ⟨_,edge,u₀⟩
    exact ⟨_,_,newEdge,(hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ raw
      (link_place newEdge) (.inl ncy)).mpr pos,cp⟩
  rintro ⟨_,_,e,b,c⟩
  obtain ⟨_,_,rt,edge,u₀⟩ := (hot.origins s raw ord e).resolve_right (fun h => ne h.1)
  obtain ⟨_,d⟩ := dv.audience.ordinary hot.src (hot.old (into edge)) (hot.src.targets.target edge)
  have u₁ := Twin.reverse s sh.map hot.map win d u₀ c ((sp.lt d last₀).mpr (into edge))
  rcases rt with ⟨cy,l⟩|⟨off,rfl⟩
  · obtain ⟨_,pos,l'⟩ := hot.paired_pull s tab hs₀ tgt new dv nr pivot bank₀ next₀ plan
      raw cy (link_place edge) (link_place e) l b
    exact (sh.raise_link s vis (.inl ⟨cone.mpr cy,ne'⟩) l').mpr
      ⟨_,(dv.links t ord).mpr ⟨_,_,edge,pos,d⟩,u₁⟩
  have pos := (hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ raw (link_place e) (.inl off)).mp b
  exact (sh.mirror s vis (off_cone sh.src ord' (fun h => off (cone.mp h))) ne' _ _).mpr
    ⟨_,(dv.links t ord).mpr ⟨_,_,edge,pos,d⟩,u₁⟩

#print axioms Burn.blue_tile

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
