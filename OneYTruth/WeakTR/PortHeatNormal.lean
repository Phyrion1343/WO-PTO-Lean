import OneYTruth.WeakTR.PortHeatTail

/-! Local columns keep their normal kind, their permitted nonreal letters and a finite tail. -/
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


omit hot s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem local_transport (l : LocalAt b f l₀ y) (q : lookup f y z)
    (tgt : HasWords W₀ d') (t : lookup W₀ v w)
    (tr : Transport Eq (Image h k) z w) (lab : Kind l₂ v (normal A))
    (eq : ∀ i, SizeAt W₀ v i ↔ SizeAt f y i) : LocalAt b W₀ l₂ v := by
  obtain ⟨_,⟨_,_,a,r,p⟩,u⟩ := l
  refine ⟨lab,⟨_,_,(eq _).mpr a,r,p⟩,?_⟩
  intro i w' a l b
  obtain rfl := tgt.1 _ _ _ t l
  by_cases ad : ∃ i, a = Addr i
  · exact .inl ad
  obtain ⟨_,_,b⟩ := b
  obtain ⟨_,_,_,d,rfl,rfl,⟨_,_,_,e,_⟩|⟨_,rfl⟩⟩ := tr.spec.mp b.1
  · exact (ad ⟨_,e⟩).elim
  obtain ⟨v,c⟩ := (u _ _ _ q ⟨_,_,d,b.2⟩).resolve_left ad
  exact .inr ⟨(eq _).mpr v,c⟩

theorem Burn.normal (p : Image h k y v) (l : LocalAt b f l₀ y)
    (high : Cone f l₀ r x y → mem b r) : LocalAt b W₀ l₂ v := by
  have lab := (kind_image s hot.map hot.lab p).mpr l.1
  obtain ⟨_,q⟩ := hot.src.word (hot.member p)
  obtain ⟨_,t⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  by_cases cone : Cone f l₀ r x y
  case neg =>
    have cold := off_cone hot.src (.inl l.1) cone
    have ne : y ≠ x := by rintro rfl; exact cone hot.fire.root
    exact local_transport l q hot.tab.words t (hot.cold s p q t cold ne) lab
      (fun _ => hot.cold_size s p cold ne)
  obtain ⟨m,_,_⟩ := (hot.map.eq _ _ _).mp p
  have fin := m.up (omega_ord _) hot.map.copies
  obtain ⟨a,_,e,n,j⟩ := l.2.1
  have old : TailAt b a := ⟨_,n,j⟩
  obtain ⟨_,_,word⟩ := hot.tab.words.2 _ _ t
  have sz := show SizeAt W₀ v _ from ⟨_,t,word⟩
  have real : (∃ a, SizeAt W₀ v a ∧ TailAt b a) →
      (∀ i, HasPlace W₀ i v → ∃ w, Link W₀ i v w) → LocalAt b W₀ l₂ v := by
    rintro ⟨_,r,_,h,y⟩ fromPlace
    refine ⟨lab,⟨_,_,r,h,y⟩,?_⟩
    intro i w z b a
    obtain rfl := hot.tab.full.single t b
    obtain ⟨_,u⟩ := fromPlace i ⟨_,_,t,a⟩
    exact .inl ⟨_,word.unique a ((Link.address hot.tab.words t).mp u)⟩
  by_cases ne : y = x
  · subst y
    obtain ⟨o,a₀,u,lr⟩ := hot.fire.2.2.1
    obtain rfl := e.unique hot.src.words u
    rcases at_zero (hot.count p) with rfl|nk
    · obtain ⟨_,_,⟨_,q',y⟩,z⟩ := hot.head_height s p (sum_zero s o)
      obtain rfl := before_eq z lr
      obtain ⟨_,b⟩ := hot.fixed s p q (.inl rfl)
      exact ⟨lab,⟨_,_,⟨_,q',y⟩,n,j⟩,by
        intro i w z t g
        obtain rfl := hot.tab.full.single t b
        exact (l.2.2 _ _ _ q g).imp_right (fun h =>
          ⟨by obtain ⟨_,q₀,u⟩ := h.1; exact ⟨_,(hot.fixed s p q₀ (.inl rfl)).2,u⟩,h.2⟩)⟩
    obtain ⟨_,d⟩ := precedes fin nk
    have m' := (omega_ord _).1 _ fin _ d.1
    obtain ⟨_,a⟩ := hot.map.full (.inl (m.down hot.map.count d.1)) hot.map.first
    obtain ⟨_,t⟩ := plus s o (member_ord (omega_ord _) m')
    obtain ⟨sz',own⟩ := hot.head s p d a t
    exact real ⟨_,sz',(old.next s lr o).add s m' t⟩
      (fun _ b => ⟨_,(own _ _).mpr ⟨b.span hot.tab.words sz',rfl⟩⟩)
  have inter : Interior f l₀ r x y := ⟨cone,ne⟩
  have h := hot.heated s p (.inl inter) e sz
  refine real ⟨_,sz,old.shift s fin (high cone) h⟩ ?_
  intro i pl
  obtain ⟨j,g⟩ := Slide.total s hot.ord (hot.count p) hot.positive (pl.ord hot.tab.words)
  obtain ⟨_,_,u,b₀⟩ := (hot.raise_place s p (.inl inter) g).mp pl
  obtain ⟨z,rfl⟩ := (l.2.2 _ _ _ u b₀).resolve_right (by
    rintro ⟨r,_⟩
    obtain rfl := e.unique hot.src.words r
    exact opposite (member_ord hot.ord (high cone)) (inter.height s hot.src (hot.member p) e).2 (high cone))
  have edge : Link f j y z := ⟨_,u,b₀⟩
  obtain ⟨_,w⟩ := hot.map.full m (hot.earlier p (.edge edge))
  exact ⟨_,(hot.raise_link s p (.inl inter) g).mpr ⟨_,edge,w⟩⟩

#print axioms Burn.normal

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
