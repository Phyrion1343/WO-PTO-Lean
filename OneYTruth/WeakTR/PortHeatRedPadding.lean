import OneYTruth.WeakTR.PortHeatRedSizes

/-! Computing the extent of the star padding at a seam and on every other copy. -/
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

include hs₀ tgt book red data₀ rs
omit sh in
theorem Burn.red_end (p : Image g k y w) (hy : mem y reds)
    (sz : SizeAt W₀ w j) (co : Coord b tickets' w j t) :
    (∃ i z, SizeAt f y i ∧ Coord b tickets y i z ∧ Le z t) ∧
    (y = x → mem (zero A) k → Time F k t) := by
  have raw := hot.map.origin s p
  have h := dv.rows.1 _ hy
  by_cases eq : y = x
  · subst y
    rcases at_zero (hot.count raw) with rfl|n
    · have o := (hot.first_size s raw).mp sz
      obtain rfl := o.unique hot.src.words data₀.size
      have pl := SizeAt.place sz ⟨data₀.pos,.inr rfl⟩
      have u := (hot.coord_same s tab dv.rows dv.bill rs.coords raw h
        (.low data₀.step.1) pl (.inr (.inl data₀.step.1))).mp co
      exact ⟨⟨_,_,o,u,.inr rfl⟩,fun _ l => (SetTree.irrefl _ l).elim⟩
    have k₁ := (hot.map.coordinates p).1
    have fin := k₁.up (omega_ord _) hot.map.copies
    obtain ⟨_,l⟩ := precedes fin n
    obtain ⟨_,a₀⟩ := plus s hot.ord (member_ord (hot.count raw) l.1)
    obtain ⟨_,q⟩ := hot.map.full (.inl (k₁.down hot.map.count l.1)) hot.map.first
    obtain ⟨_,t₀,_⟩ := Time.total F fin
    obtain ⟨m,_,e⟩ := hot.root_end s tab dv.rows data₀ raw l t₀ a₀ q
    obtain rfl := sz.unique tgt.words m
    have pl := SizeAt.place m ⟨a₀.le.down a₀.ord hot.positive,.inr rfl⟩
    obtain rfl := book.single ((hs₀.at_image s hot.map raw).mpr h) pl rs.coords.base e co
    exact ⟨⟨_,_,data₀.size,data₀.last,t₀.above s rs.coords (rs.index_lt s data₀.small) data₀.ser⟩,
      fun _ _ => t₀⟩
  obtain ⟨_,sz₀,_⟩ := (hot.src.points _ (hot.member raw)).positive
  have u := hot.red_shift s tab dv.rows dv.bill rs.coords red raw
    (.inl (dv.rows.2.1 _ h).2.1.1) eq sz₀ sz
  exact ⟨⟨_,_,sz₀,(u.2 h _).mp co,.inr rfl⟩,fun e => (eq e).elim⟩

include cut rs₀ ts in
theorem Burn.red_letters :
    RowLetters (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ := by
  rintro i w a' b' ⟨k,j,y,q,p,t⟩ ord l d
  have r₀ := hot.map.origin s p
  have o := (hot.ord_copy s r₀).mp ord
  obtain ⟨_,u⟩ := hot.src.word (hot.member r₀)
  obtain ⟨_,v⟩ := sh.inp.all _ (sh.map.coordinates q).2.1
  obtain ⟨low,pad,tail⟩ := dv.letters t o v u
  simp_rw [hs₀.at_image s hot.map r₀,rs₀.at_image s hot.map r₀]
  have eq : j = x' → y = x := fun e => dv.audience.spine.single t (e.symm ▸ cut)
  refine ⟨?_,?_,?_⟩
  · intro hy a z e out₀ at₀
    obtain ⟨pl,org⟩ := hot.local_tail s dv.rows r₀ hy d u out₀ at₀
    refine sh.outside s q l v out₀ (low hy _ _ e out₀ org) ?_
    intro m h nk _
    obtain rfl := pl.resolve_right (fun n => n (eq h))
    exact (SetTree.irrefl _ nk).elim
  · intro hy a e sz c i₁ hi
    obtain ⟨⟨_,_,h,y,z⟩,n⟩ := hot.red_end s tab hs₀ tgt book dv red data₀ rs p hy sz c
    have z' := z.up (hi.2.ord (rs.ord s)) hi.1
    refine sh.outside s q l v (.inr (.inl rfl)) (pad hy _ _ h y _ ⟨z',hi.2⟩) ?_
    intro m a b u
    obtain rfl := Time.single F (n (eq a) b) ((ts _ _).mp u).2
    exact hi.1
  intro no
  obtain ⟨ne,cold⟩ := hot.disjoint s dv.rows r₀ no data₀.home
  have a := (sh.column s q l v).resolve_right (fun h => ne (eq h.1))
  exact ((SameTail.forward a.2).trans (tail no)).trans
    (SameTail.moved (hot.cold s r₀ u d (off_cone hot.src o cold) ne))

#print axioms Burn.red_letters

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
