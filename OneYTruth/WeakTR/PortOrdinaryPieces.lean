import OneYTruth.WeakTR.PortOrdinaryBorder

/-! The two sides of a cut at the new root correspond separately, with an empty lower side for an exit. -/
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
include dv

variable (at₀ : D v u) (cut : D x' x) (can : CanPay f l₀ u j) (hit : Link f j u x)
    (lst : ListAt f u x j c t) (seam : CutAt f u x j m)
    (ep : Endpoint b homes tickets u m m')
include can hit seam ep

include at₀ lst in
theorem Display.low_piece (seen : Frame e p₁ f' l₁) :
    (Le i' m' ∧ Link f' i' v w) ↔
      ∃ i y, Le i m ∧ Link f i u y ∧ Position b homes tickets x i i' ∧ D w y := by
  have l := link_place hit
  have o := l.ord dv.raw.words
  have h : HasPlace f m u ∨ m = zero A := by
    rcases at_zero (member_ord o seam.1) with a|a
    · exact .inr a.symm
    exact .inl (l.earlier dv.raw.words (.inl seam.1) a)
  rcases can with ok|⟨_,rfl⟩
  · have ord := ok.imp And.left And.left
    have px {i y} (p : Link f i u y) (r : Le i m) : HasPlace f i x := by
      obtain ⟨_,w⟩ := dv.raw.word (dv.raw.inside _ _ _ (dv.raw.prior _ _ _ hit).1 hit)
      obtain ⟨_,_,a⟩ := dv.raw.words.2 _ _ w
      exact SizeAt.place ⟨_,w,a⟩ ⟨(p.pos dv.raw.words).1,
        (dv.raw.input hit lst).fits _ _ w a _ (r.up o seam.1)⟩
    constructor
    · rintro ⟨le,q⟩
      obtain ⟨_,_,a,b,c⟩ := (dv.links at₀ ord).mp q
      have r := (ep.prefix s dv.raw dv.bill rs.coords rs.tickets (link_place a) h b).mp le
      exact ⟨_,_,r,a,(dv.bill.at_border s dv.raw dv.rows rs.coords ord hit (r.up o seam.1)
        (px a r)).mp b,c⟩
    rintro ⟨_,_,r,p,q,t⟩
    have b := (dv.bill.at_border s dv.raw dv.rows rs.coords ord hit (r.up o seam.1)
      (px p r)).mpr q
    exact ⟨(ep.prefix s dv.raw dv.bill rs.coords rs.tickets (link_place p) h b).mpr r,
      (dv.links at₀ ord).mpr ⟨_,_,p,b,t⟩⟩
  obtain rfl := seam.first rfl
  obtain rfl := (Endpoint.fixed rs.coords.base (at_zero rs.coords.base).symm).mp ep
  constructor
  · rintro ⟨l,p⟩
    exact (SetTree.zero _ _ (l.down (zero_ord _) (p.pos
      seen.words).1)).elim
  rintro ⟨_,_,l,p,_⟩
  exact (SetTree.zero _ _ (l.down (zero_ord _) (p.pos dv.raw.words).1)).elim

include cut lst in
theorem Display.high_piece (seen : Frame e p₁ f' l₁) :
    (mem m' i' ∧ Link f' i' x' w) ↔
      ∃ i y, mem m i ∧ Link f i x y ∧ Position b homes tickets x i i' ∧ D w y := by
  have p := dv.bill.end_border s dv.raw dv.rows rs.coords hit lst can seam ep
  have root := dv.raw.targets.target hit
  have h : HasPlace f m x ∨ m = zero A := by
    rcases at_zero (member_ord (hit.pos dv.raw.words).2 seam.1) with a|a
    · exact .inr a.symm
    obtain ⟨_,w⟩ := dv.raw.word (dv.raw.inside _ _ _ (dv.raw.prior _ _ _ hit).1 hit)
    obtain ⟨_,_,v⟩ := dv.raw.words.2 _ _ w
    exact .inl (SizeAt.place ⟨_,w,v⟩ ⟨a,(dv.raw.input hit lst).fits _ _ w v _ seam.1⟩)
  have o := member_ord (hit.pos dv.raw.words).2 seam.1
  have o' := p.ord dv.raw dv.bill rs.coords h
  constructor
  · rintro ⟨l,q⟩
    obtain ⟨_,_,a,b,c⟩ := (dv.links cut root).mp q
    refine ⟨_,_,?_,a,b,c⟩
    rcases SetTree.Build.compare _ _ o (a.pos dv.raw.words).2 with n|n
    · exact n
    have t := (p.prefix s dv.raw dv.bill rs.coords rs.tickets (link_place a) h b).mpr
      (n.symm.imp id Eq.symm)
    exact (opposite o' t l).elim
  rintro ⟨_,_,l,a,b,c⟩
  have q := (dv.links cut root).mpr ⟨_,_,a,b,c⟩
  refine ⟨?_,q⟩
  rcases SetTree.Build.compare _ _ o' (q.pos seen.words).2 with n|n
  · exact n
  have t := (p.prefix s dv.raw dv.bill rs.coords rs.tickets (link_place a) h b).mp
    (n.symm.imp id Eq.symm)
  exact (opposite o t l).elim

#print axioms Display.low_piece
#print axioms Display.high_piece

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
