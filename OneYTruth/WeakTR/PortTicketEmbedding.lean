import OneYTruth.WeakTR.PortTicketCoord

/-! The coordinates of one local word define an embedding of cuts, with identity all the way through A. -/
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


variable (src : Frame d p₀ f l₀) (book : Booked op b f homes tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

def Stretch (b tickets y a i v : Obj A) :=
  Le i a ∧ Coord b tickets y i v

theorem stretch_low (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (y₀ : Shown B Γ l) (a₀ : Shown B Γ α) (i₀ : Shown B Γ β) (v₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Stretch (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (le_def s i₀ a₀)
    (coord_low s b₀ t₀ y₀ i₀ v₀))


variable (hy : mem y homes) (sz : SizeAt f y a)
include src book bank₀ hy sz

omit src s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Booked.embedding_single : Single (Stretch b tickets y a) := by
  rintro i v w ⟨m,p⟩ ⟨_,q⟩
  obtain ⟨_,_,u⟩ := show SizeAt f y a from sz
  rcases at_zero (m.ord u.finish) with rfl|h
  · rcases p with ⟨_,rfl⟩|⟨e,_⟩
    · rcases q with ⟨_,rfl⟩|⟨e,_⟩
      · rfl
      exact (SetTree.zero _ _ e).elim
    exact (SetTree.zero _ _ e).elim
  exact book.single hy (SizeAt.place sz ⟨h,m⟩) bank₀.base p q

include next₀

theorem Booked.embedding (end₀ : Coord b tickets y a v) :
    Embeds (Stretch b tickets y a) a v := by
  have oa : IsOrd a := by obtain ⟨_,_,w⟩ := sz; exact w.finish
  have one := book.embedding_single bank₀ hy sz
  have zero₀ : Stretch b tickets y a (zero A) (zero A) :=
    ⟨(at_zero oa).symm,.inl ⟨(at_zero bank₀.base).symm,rfl⟩⟩
  have last₀ : Stretch b tickets y a a v := ⟨.inr rfl,end₀⟩
  have lt : ∀ ⦃i j w z⦄, Le j a → Stretch b tickets y a i w → Stretch b tickets y a j z →
      mem i j → mem w z := by
    intro i j w z m p q h
    have u := Le.up (at_zero (member_ord (m.ord oa) h)).symm (m.ord oa) h
    exact book.strict s src bank₀ next₀ hy (SizeAt.place sz ⟨u,m⟩) p.2 q.2 h
  refine ⟨one,?_,zero₀,last₀,?_,lt⟩
  · rcases at_zero oa with h|h
    · have e := one last₀ (h ▸ zero₀)
      exact e.symm ▸ oa
    exact member_ord bank₀.cap (book.boundary bank₀ hy (SizeAt.place sz ⟨h,.inr rfl⟩) end₀)
  intro i m
  have ex : ∃ z, Stretch b tickets y a i z := by
    rcases at_zero (m.ord oa) with rfl|h
    · exact ⟨_,zero₀⟩
    obtain ⟨_,p⟩ := book.coord hy (SizeAt.place sz ⟨h,m⟩) bank₀.base (m.ord oa)
    exact ⟨_,m,p⟩
  obtain ⟨z,p⟩ := ex
  exact ⟨_,p,m.elim (fun r => .inl (lt (.inr rfl) p last₀ r))
    (fun r => .inr (one (r ▸ p) last₀))⟩

theorem Booked.cuts (end₀ : Coord b tickets y a v) :
    CutsMap (Stretch b tickets y a) a v := by
  have oa : IsOrd a := by obtain ⟨_,_,w⟩ := sz; exact w.finish
  exact (book.embedding s src bank₀ next₀ hy sz end₀).cutsMap s
    (stretch_low s (.const _ _) (.const _ _) (.const _ _) (.const _ _)) oa

#print axioms Booked.cuts

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
