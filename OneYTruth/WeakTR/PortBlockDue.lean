import OneYTruth.WeakTR.PortBlockPath

/-! A copied red F is charged to its own owner, including copies whose owner lies before the cut. -/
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


variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp


theorem BlockCopy.same_owner (p : Image h k r t) (q : Image g k' i w)
    (a : Image g k' r t) (par : lookup p₀ i r) (chip : Kind l₀ i (chipF A)) :
    Image h k i w := by
  have ni := (cp.map.coordinates q).2.1
  rcases SetTree.Build.compare _ _ (member_ord cp.map.ord ni)
    (member_ord cp.map.ord cp.map.first) with l|l|l
  · have e := cp.map.single _ (cp.map.origin s q) (cp.map.fixed (cp.map.coordinates q).1 l)
    exact e.symm ▸ cp.map.fixed ((cp.map.eq _ _ _).mp p).1 l
  · exact (cp.root.off_chip cp.src.data.single (.inl chip) l).elim
  obtain ⟨_,e,n⟩ := cp.src.tree.over s cp.tip.1.1 cp.path (.inl ni) l
  obtain rfl := cp.src.tree.single par e
  obtain rfl := (cp.map.block_unique p n (cp.map.origin s a) n).1
  exact cp.map.origin s q

theorem BlockCopy.due_order (p : Image h k y v) (q : Image h k i w)
    (t : mem v w ∨ Under (lookup p₂) v w) : mem y i ∨ Under (lookup p₀) y i := by
  rcases t with l|⟨t,l⟩
  · exact .inl ((image_strict s cp.map p q).mpr l)
  have h := (image_strict s cp.map q p).mpr l
  refine .inr ⟨?_,h⟩
  rcases ((cp.map.eq _ _ _).mp q).2.2 with ⟨a,rfl⟩|⟨n,b⟩
  · exact cp.frozen s p a t
  have oy := member_ord cp.map.ord ((cp.map.eq _ _ _).mp p).2.1
  exact cp.read_path s (cp.map.block p (.inl (n.up oy h))) b t

variable (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
include vis
variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
include mrk mrk' bk

theorem BlockCopy.pays (p : Image h k y v) (a₀ : Image h k r t)
    (red : mem r reds) (nap : Rest d p₀ f l₀ r k₀ z) (new : Rest d' p₂ W₀ l₂ t k₀ z')
    (pay : PaysFor cost d p₀ l₀ r z y m₀) (om : IsOrd m₀) :
    PaysFor cost d' p₂ l₂ t z' v m₀ := by
  rintro w a ⟨n,h₀,par,chip,earlier⟩ next
  obtain ⟨_,i,_,ni,q⟩ := cp.map.all s n
  obtain ⟨_,r',_⟩ := cp.map.canonical s q
  have b := (cp.kind s r').mp chip
  obtain ⟨_,a₁,par₀⟩ := cp.pull r' (cp.root.off_chip cp.src.data.single (.inl b)) par
  obtain rfl := cp.map.origin_eq s (cp.map.origin s a₁) a₀
  have m := cp.same_owner s a₀ r' a₁ par₀ b
  have l := (image_strict s cp.map (cp.pull_rest s a₀ nap (cp.below vis a₀ red nap) new) m).mpr h₀
  have rel := cp.due_order s p m earlier
  obtain ⟨_,pr⟩ := fee_exists s cp.src mrk bk (.inr rfl) i
  exact (cp.fee_le s mrk mrk' bk r' pr next).chain
    (pay _ _ ⟨cp.old ni,l,par₀,b,rel⟩ pr) om

#print axioms BlockCopy.pays

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
