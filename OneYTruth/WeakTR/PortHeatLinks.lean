import OneYTruth.WeakTR.PortHeatTable

/-! Coordinate formulas on every non-root column, whether moved horizontally or raised. -/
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


theorem Burn.cold_size (p : Image h k y v) (l : ¬Warm f l₀ r x y) (ne : y ≠ x) :
    SizeAt W₀ v a ↔ SizeAt f y a := by
  obtain ⟨_,q⟩ := hot.src.word (hot.member p)
  obtain ⟨_,b⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  obtain ⟨_,_,z⟩ := hot.src.words.2 _ _ q
  have w := moved_word s z (image_low s _ _) (hot.map.single _) (hot.all p q)
    (hot.cold s p q b l ne)
  have e : SizeAt W₀ v _ := ⟨_,b,w⟩
  have u : SizeAt f y _ := ⟨_,q,z⟩
  exact ⟨fun t => e.unique hot.tab.words t ▸ u,fun t => u.unique hot.src.words t ▸ e⟩

theorem Burn.lifted (p : Image h k y v) (l : Warm f l₀ r x y)
    (q : lookup f y z) (a₀ : Word (zero A) a z)
    (q' : lookup W₀ v w) (b₀ : Word (zero A) b w) : Lifted r k h z w a b := by
  have oy := hot.member p
  have t : Trace (Link f r) y x := l.elim (fun t => t.1.2) And.right
  have xy := t.le s (hot.src.inside _) oy (member_ord hot.src.tree.ord oy)
    (fun _ _ _ a => (hot.src.prior _ _ _ a).2)
  rcases hot.starts p xy q' with ⟨rfl,b⟩|⟨_,⟨e,_⟩|⟨_,_,u,a⟩⟩
  · obtain rfl := hot.src.full.single q b
    obtain rfl := word_length a₀ b₀
    refine ⟨ShiftRow.id_zero s hot.ord hot.positive a₀.finish,?_⟩
    intro i j z v
    obtain rfl := v.id_zero s
    exact address_copy (hot.fixed s p q (.inl rfl)).1
  · rcases l with l|l
    · exact (l.2 e).elim
    exact (hot.fire.root.1.off_chip hot.src.data.single l.1 e).elim
  obtain rfl := hot.src.full.single q u
  exact lift_heat s (hot.count p) (a.resolve_right (fun h => h.1 l)).2 a₀ b₀
    (hot.map.single _) (hot.all p q)

theorem Burn.heated (p : Image h k y v) (l : Warm f l₀ r x y)
    (sz : SizeAt f y a) (sz' : SizeAt W₀ v b) : ShiftRow r k a b := by
  obtain ⟨_,q,t⟩ := sz
  obtain ⟨_,q',t'⟩ := sz'
  exact (hot.lifted s p l q t q' t').1

theorem Burn.raise_link (p : Image h k y v) (l : Warm f l₀ r x y)
    (q : Slide r k i j) :
    Link W₀ j v w ↔ ∃ z, Link f i y z ∧ Image h k z w := by
  obtain ⟨_,a⟩ := hot.src.word (hot.member p)
  obtain ⟨_,b⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  obtain ⟨_,_,a'⟩ := hot.src.words.2 _ _ a
  obtain ⟨_,_,b'⟩ := hot.tab.words.2 _ _ b
  rw [Link.address hot.tab.words b,(hot.lifted s p l a a' b b').2 _ _ _ q]
  exact exists_congr fun _ => and_congr_left' (Link.address hot.src.words a).symm

theorem Burn.raise_place (p : Image h k y v) (l : Warm f l₀ r x y)
    (q : Slide r k i j) : HasPlace W₀ j v ↔ HasPlace f i y := by
  obtain ⟨_,a,_⟩ := (hot.src.points _ (hot.member p)).positive
  obtain ⟨_,b⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  obtain ⟨_,_,t⟩ := hot.tab.words.2 _ _ b
  have sz := show SizeAt W₀ v _ from ⟨_,b,t⟩
  have eq := q.in_port s (hot.count p) hot.positive (hot.heated s p l a sz)
  exact ⟨fun h => SizeAt.place a (eq.mp (h.span hot.tab.words sz)),
    fun h => SizeAt.place sz (eq.mpr (h.span hot.src.words a))⟩

#print axioms Burn.raise_link
#print axioms Burn.raise_place

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
