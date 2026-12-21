import OneYTruth.WeakTR.PortResult

/-! Issue the first seam of the shortest bad list, using fully coded positions. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.length (p : ListAt f u x j a t) (q : ListAt f u x j b t) : a = b := by
  rcases SetTree.Build.compare _ _ p.ord q.ord with m|m|m
  · obtain ⟨_,k⟩ := q.2.2.1 _ ⟨Le.up (at_zero p.ord).symm q.ord m,.inr rfl⟩
    exact (opposite p.ord (p.at_index k).1.2 m).elim
  · exact m
  obtain ⟨_,k⟩ := p.2.2.1 _ ⟨Le.up (at_zero q.ord).symm p.ord m,.inr rfl⟩
  exact (opposite q.ord (q.at_index k).1.2 m).elim

theorem Result.unpack (q : ListAt f u x j a t) (r : Result p₀ f t₀ u x j t z) :
    ∃ b g e h, AddressMap x u a b g e h ∧ Render p₀ f t₀ x u g h t e z := by
  obtain ⟨_,_,_,_,_,l,c,w⟩ := r
  obtain rfl := q.length l
  exact ⟨_,_,_,_,(packed_iff s).mp c,w⟩

theorem Input.issue (p : Input f d x u j a t)
    (c₀ : Frozen K J b scene top good lib)
    (k : WRel K) (m : Result p₀ f t₀ u x j t y) (bad : Bad K y)
    (del : ¬ Leads K (Result p₀ f t₀ u x j) f u x j (zero A))
    (o : IsOrd b) (l : Le j b) (v : mem (tag₁ A) j)
    (w : mem f scene) (c : mem t₀ scene) (labels : MapOn (lookup t₀) u) :
    ∃ h y m h' z, Issued K (Result p₀ f t₀ u x j) f u x j h y m h' z ∧
      mem z good ∧ WordAt b (tag₁ A) m b ∧ Candidate b good lib m b (replyA m z) := by
  obtain ⟨_,_,_,_,r,_⟩ := m.unpack s p.cuts
  exact issue_first s c₀ k (result_rel s p₀ f t₀ u x j)
    ⟨t,y,p.cuts,m,bad⟩ del o l v fun _ _ h =>
    (p.other h).result s r.old c₀.closed c₀.numbers w c labels p₀

#print axioms Input.issue
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
