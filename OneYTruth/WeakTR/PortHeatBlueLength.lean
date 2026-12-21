import OneYTruth.WeakTR.PortHeatBlueLinks

/-! Compression commutes with the rise of a blue column, including the change of length at the new root. -/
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
include bank₀ next₀ cut sh pivot

omit tab nr dv bank₀ next₀ cut sh pivot in
theorem Burn.off_size (p : Image h k y w) (ord : Ordinary l₀ y)
    (off : ¬Cone f l₀ r x y) : SizeAt W₀ w i ↔ SizeAt f y i :=
  hot.cold_size s p (off_cone hot.src ord off) (by rintro rfl; exact off hot.fire.root)

omit hot tab dv nr bank₀ next₀ cut sh pivot [Nonempty R] in
theorem Burn.new_size (sh : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
    (p : Image h k y w) : ∃ i, SizeAt W₀ w i := by
  obtain ⟨_,b⟩ := (sh.tab.full.2 _ (sh.map.bound s p)).exists
  obtain ⟨_,_,u⟩ := sh.tab.words.2 _ _ b
  exact ⟨_,_,b,u⟩

omit tab in
theorem Burn.off_sizes (p : Image h k y w) (q : Image h' k y' w')
    (t : D y' y) (o : Ordinary l₀ y) (off : ¬Cone f l₀ r x y) :
    (∀ i, SizeAt W₀ w i ↔ SizeAt f y i) ∧ (∀ j, SizeAt W₁ w' j ↔ SizeAt f' y' j) := by
  have n := fun h => off ((dv.exact_cone s hot.fire cut nr pivot bank₀ next₀ sh.src t).mp h)
  have o' : Ordinary l₁ y' := by
    obtain ⟨m,a,b⟩ := dv.sizes t o
    by_cases red : mem y reds
    · exact .inr (m red).1
    by_cases hy : mem y homes
    · exact .inl (a ⟨hy,red⟩).1
    exact o.imp ((b hy).1 _) ((b hy).1 _)
  exact ⟨fun _ => hot.off_size s p o off,fun _ => sh.off_size s q o' n⟩

include hs₀ plan new in
theorem Burn.cone_end (p : Image h k y w) (q : Image h' k y' w')
    (t : D y' y) (cy : Cone f l₀ r x y) :
    ∃ i j, SizeAt W₀ w i ∧ SizeAt W₁ w' j ∧ Endpoint b homes' tickets' w i j := by
  have n := hot.member p
  have cy' := dv.image_cone s hot.fire cut nr pivot bank₀ next₀ t cy
  have sp := dv.audience.spine
  have high := fun (hy : mem y homes) => (hs₀.at_image s hot.map p).mpr hy
  have away := fun (hy : ¬mem y homes) m => hy ((hs₀.at_image s hot.map p).mp m)
  by_cases eq : y = x
  · subst y
    obtain rfl := sp.inj sh.src.tree.ord t cut
    rcases at_zero (hot.count p) with rfl|nk
    · have sz := (hot.first_size s p).mpr pivot.size
      have sv := (sh.first_size s q).mpr (show SizeAt f' y' z₀ from by
        obtain ⟨_,_,a,l⟩ := dv.pivot_height hot.fire cut nr pivot
        exact before_eq l pivot.step ▸ a)
      refine ⟨_,_,sz,sv,?_⟩
      rcases pivot.coord with ⟨hx,c⟩|⟨hx,c⟩
      · exact .inl ⟨high hx,hot.plain_coord s tab dv.rows dv.bill p hx
          (SizeAt.place pivot.size ⟨pivot.pos,.inr rfl⟩) (.inr pivot.old.1) c⟩
      exact .inr ⟨away hx,c⟩
    have m := ((hot.map.eq _ _ _).mp p).1
    obtain ⟨k',l⟩ := precedes (m.up (omega_ord _) hot.map.copies) nk
    have le : Le k' c := .inl (m.down hot.map.count l.1)
    obtain ⟨_,a⟩ := hot.map.full le hot.map.first
    obtain ⟨_,b⟩ := sh.map.full le sh.map.first
    obtain ⟨_,u⟩ := plus s hot.ord (le.ord hot.map.count)
    obtain ⟨_,v⟩ := plus s sh.ord (le.ord hot.map.count)
    exact ⟨_,_,(hot.head s p l a u).1,(sh.head s q l b v).1,
      hot.blue_end s tab hs₀ dv nr pivot bank₀ next₀ plan p l u v a⟩
  have ne : y' ≠ x' := fun e => eq (sp.single t (e.symm ▸ cut))
  obtain ⟨i,sz,pos⟩ := (hot.src.points _ n).positive
  obtain ⟨j,sz'⟩ := hot.new_size s p
  obtain ⟨j',vis⟩ := sh.new_size s q
  have r₀ := hot.heated s p (.inl ⟨cy,eq⟩) sz sz'
  have h := Interior.height s hot.src ⟨cy,eq⟩ n sz
  obtain ⟨_,bl,fr⟩ := dv.sizes t cy.1
  refine ⟨_,_,sz',vis,?_⟩
  by_cases hy : mem y homes
  · have pl := SizeAt.place sz ⟨pos,.inr rfl⟩
    obtain ⟨_,co⟩ := dv.bill.1.coord hy pl bank₀.base (pl.ord hot.src.words)
    have clean := dv.cone_clean s hot.fire nr n cy
    have old := (bl ⟨hy,clean⟩).2 _ _ sz co
    have s₀ := sh.heated s q (.inl ⟨cy',ne⟩) old vis
    have rt : Retain f l₀ r x y k i j := .inl ⟨cy,r₀⟩
    have jp := (hot.keep_place s p cy.1 rt).mpr pl
    have hi := Le.down h.2 (pl.ord hot.src.words) (hot.pivot_high s dv.rows p hy cy)
    obtain ⟨_,_,tick,a,b,_⟩ := dv.bill.1 _ _ hy hi pl
    obtain rfl := dv.bill.1.single hy pl bank₀.base co (.inr ⟨hi,_,tick⟩)
    obtain ⟨_,_,u,_,m,_⟩ := new.1 _ _ (high hy) ((hot.above s dv.rows p hy rt.route).mpr hi) jp
    obtain ⟨_,_,_,tick',adj⟩ := (hot.retained s tab p jp rt).mp u
    obtain ⟨_,rfl⟩ := (dv.bill.1.entry hy hi pl tick).2.2.2 _ _ tick'
    obtain rfl := adj.single s (hot.count p) (pl.ord hot.src.words) (.inl ⟨cy,h.2,nr,s₀⟩)
    exact .inl ⟨high hy,.inr ⟨(hot.above s dv.rows p hy rt.route).mpr hi,_,u⟩⟩
  have hx := fun m => hy ((dv.rows.at_heat s dv.raw n cy hot.fire.2.2.1).mpr m)
  obtain rfl := pivot.away hx hot.ord
  exact .inr ⟨away hy,ShiftRow.single s (hot.count p)
    (sh.heated s q (.inl ⟨cy',ne⟩) ((fr hy).2 _ sz) vis) r₀⟩

#print axioms Burn.cone_end

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
