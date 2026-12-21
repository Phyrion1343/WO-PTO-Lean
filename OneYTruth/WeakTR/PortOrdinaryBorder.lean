import OneYTruth.WeakTR.PortOrdinaryPayload

/-! At every cut in (13), the compressed coordinates coincide all the way to the predecessor, inclusive. -/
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

variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
include src rows bill bank₀

variable (ok : Ordinary l₀ u) (hit : Link f j u x)
include ok hit

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TicketRows.pull_coord (hx : mem x homes) (n : mem i j) (l : HasPlace f i x)
    (r : Coord b tickets x i w) : Coord b tickets u i w := by
  rcases r with r|⟨h,t,a⟩
  · exact .inl r
  have o := (hit.pos src.words).2
  have h₀ := (rows.2.2 _ _ _ ok hit
    (fun k => SetTree.irrefl _ (bank₀.base.1 _ k _ (o.1 _ n _ h))))
  by_cases hu : mem u homes
  · have q := (link_place hit).earlier src.words (.inl n) (l.pos src.words)
    obtain ⟨_,_,p,_⟩ := bill.1 _ _ hu h q
    obtain ⟨rfl,rfl⟩ := (bill.1.entry (h₀.mp hu) h l a).2.2.2 _ _
      (bill.2.2 _ _ _ _ _ _ hu hit h (.inl n) l p)
    exact .inr ⟨h,_,p⟩
  exact (hu (h₀.mpr hx)).elim

theorem TicketRows.at_border (n : mem i j) (l : HasPlace f i x) :
    Position b homes tickets u i w ↔ Position b homes tickets x i w := by
  have o := (hit.pos src.words).2
  refine ⟨bill.positions s src rows (src.prior _ _ _ hit).1 ok (.edge hit) bank₀.base o
    (.inl n) l,?_⟩
  by_cases low : Le i b
  · rw [Position.fixed bank₀.base low,Position.fixed bank₀.base low]
    exact id
  have e := rows.2.2 _ _ _ ok hit (fun k => low (.inl (bank₀.base.1 _ k _ n)))
  rintro (⟨a,⟨q,_⟩|⟨g,r,v,z,h,b',c,t⟩⟩|⟨a,q⟩)
  · exact (low q).elim
  · refine .inl ⟨e.mpr a,.inr ⟨g,_,_,_,h,?_,bill.pull_coord src rows bank₀ ok hit a n l c,t⟩⟩
    rcases b' with b'|⟨b',_,f⟩
    · exact .inl b'
    have oi := member_ord o n
    have p := Le.up (at_zero bank₀.base).symm (member_ord oi h.1) b'
    exact bill.pull_coord src rows bank₀ ok hit a (o.1 _ n _ h.1)
      (l.earlier src.words (.inl h.1) p) (.inr ⟨b',_,f⟩)
  exact .inr ⟨fun h => a (e.mp h),q⟩

omit ok in
theorem TicketRows.end_border (lst : ListAt f u x j c t) (can : CanPay f l₀ u j) (q : CutAt f u x j m)
    (end₀ : Endpoint b homes tickets u m m') : Endpoint b homes tickets x m m' := by
  by_cases low : Le m b
  · exact (Endpoint.fixed bank₀.base low).mpr ((Endpoint.fixed bank₀.base low).mp end₀)
  have o := (hit.pos src.words).2
  have p := q.1
  have ok : Ordinary l₀ u := by
    rcases can with t|⟨_,rfl⟩
    · exact t.imp And.left And.left
    exact (low ((q.first rfl).symm ▸ (at_zero bank₀.base).symm)).elim
  have e := rows.2.2 _ _ _ ok hit (fun k => low (.inl (bank₀.base.1 _ k _ p)))
  have l : HasPlace f m x := by
    obtain ⟨_,v⟩ := src.word (src.inside _ _ _ (src.prior _ _ _ hit).1 hit)
    obtain ⟨_,_,w⟩ := src.words.2 _ _ v
    have a := (at_zero (member_ord o p)).resolve_left
      (by intro l; exact low (l ▸ (at_zero bank₀.base).symm))
    exact SizeAt.place ⟨_,v,w⟩ ⟨a,(src.input hit lst).fits _ _ v w _ p⟩
  rcases end₀ with ⟨h,r⟩|⟨h,r⟩
  · exact .inl ⟨e.mp h,bill.align s src rows h (.edge hit) o (.inl p) l r⟩
  exact .inr ⟨fun t => h (e.mpr t),r⟩

#print axioms TicketRows.end_border

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
