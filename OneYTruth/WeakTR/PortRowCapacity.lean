import OneYTruth.WeakTR.PortRowLinks

/-! §6.1. Upper endpoints at a blue target and the unchanged foreign capacities. -/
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

def RowSizes (D : Class₂ A) (b bound homes reds tickets f l w t : Obj A) :=
  ∀ ⦃v x⦄, D v x → Ordinary l x →
    (mem x reds → Kind t v (solid A) ∧ SizeAt w v bound) ∧
    (Blue homes reds x → Kind t v (normal A) ∧ ∀ a r, SizeAt f x a →
      Coord b tickets x a r → SizeAt w v r) ∧
    (¬mem x homes → (∀ k, Kind l x k → Kind t v k) ∧ ∀ a, SizeAt f x a → SizeAt w v a)

include src rows bill bank₀ next₀

theorem Position.into_blue (q : Ordinary l₀ y) (link : Link f i y x)
    (p : Position b homes tickets y i j) (blue : Blue homes reds x)
    (h : HeightAt f x c) (lt : Le i c) (sz : SizeAt f x a)
    (t : Coord b tickets x a v) (succ₀ : Register.Later v w) (ow : IsOrd w) : Le j w := by
  have n := (src.prior _ _ _ link).1
  have l := link_place link
  obtain ⟨_,sz',pos⟩ := (src.points x (rows.2.1 _ blue.1).1).positive
  obtain rfl := sz'.unique src.words sz
  rcases lt with u|rfl
  · obtain ⟨o,_,a₀,r⟩ := h
    obtain rfl := a₀.unique src.words sz
    have low := SizeAt.place sz ⟨l.pos src.words,r.2 _ u⟩
    have p' := bill.positions s src rows n q (.edge link) bank₀.base (l.ord src.words)
      (.inr rfl) low p
    exact .inl (Le.up (p'.limits s src bill bank₀ next₀ low blue.1 sz t).2 ow succ₀.1)
  have high := (rows.2.1 _ blue.1).2.1.tall src.words h
  have hy := (rows.2.2 _ _ _ q link (fun n => opposite bank₀.base (.inl n) high)).mpr blue.1
  have iv : Interior f l₀ i x y :=
    ⟨⟨q,.edge link⟩,by rintro rfl; exact SetTree.irrefl _ (src.prior _ _ _ link).2⟩
  obtain ⟨r,k⟩ := bill.1.coord hy l bank₀.base (l.ord src.words)
  have eq := later_same (bill.blue_base s src rows bank₀ next₀ blue h n iv sz pos t k)
    succ₀ (member_ord bank₀.cap (bill.1.boundary bank₀ hy l k)) ow
  exact eq ▸ ((Position.local_iff hy).mp p).upper bill.1 bank₀ hy l k

theorem RowSizes.fits (o : IsOrd bound) (above : mem cap bound)
    (rs : RowSizes D b bound homes reds tickets f l₀ f' l₁)
    (t : D v x) (q : Ordinary l₀ y) (link : Link f i y x)
    (p : Position b homes tickets y i j) :
    ∃ c, Capacity f' l₁ v c ∧ Le j c := by
  obtain ⟨c,h,l⟩ := src.targets _ _ _ link
  obtain ⟨r,b₀,f₀⟩ := rs t h.ordinary
  by_cases hx : mem x homes
  · by_cases red : mem x reds
    · refine ⟨_,.inr (r red),.inl ?_⟩
      rcases p with ⟨hy,p⟩|⟨hy,rfl⟩
      · have m := link_place link
        obtain ⟨_,z⟩ := bill.1.coord hy m bank₀.base (m.ord src.words)
        exact (p.upper bill.1 bank₀ hy m z).up o (o.1 _ above _ (bill.1.boundary bank₀ hy m z))
      have low : mem j b := Classical.byContradiction fun h =>
        hy ((rows.2.2 _ _ _ q link h).mpr hx)
      exact o.1 _ above _ (bank₀.cap.1 _ bank₀.start _ low)
    have bx : Blue homes reds x := ⟨hx,red⟩
    have ht := (h.resolve_right (fun t =>
      tag₀₁ A (pair_split (((rows.2.1 _ hx).2.1.1).unique src.data.single t.1)).2)).2
    obtain ⟨a,sz,pos⟩ := (src.points x (rows.2.1 _ hx).1).positive
    have end₀ := SizeAt.place sz ⟨pos,.inr rfl⟩
    obtain ⟨v',z⟩ := bill.1.coord hx end₀ bank₀.base (end₀.ord src.words)
    obtain ⟨_,ord,next⟩ := ordinal_next (member_ord bank₀.cap (bill.1.boundary bank₀ hx end₀ z))
    exact ⟨_,.inl ⟨(b₀ bx).1,ord,_,(b₀ bx).2 _ _ sz z,next⟩,
      p.into_blue s src rows bill bank₀ next₀ q link bx ht l sz z next ord⟩
  have e : j = i := by
    by_cases n : mem i b
    · exact (Position.fixed bank₀.base (.inl n)).mp p
    exact (Position.away (fun r => hx ((rows.2.2 _ _ _ q link n).mp r))).mp p
  subst j
  refine ⟨_,?_,l⟩
  obtain ⟨k,z⟩ := f₀ hx
  rcases h with ⟨n,o,_,s₀,a⟩|⟨n,s₀⟩
  · exact .inl ⟨k _ n,o,_,z _ s₀,a⟩
  exact .inr ⟨k _ n,z _ s₀⟩

#print axioms RowSizes.fits

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
