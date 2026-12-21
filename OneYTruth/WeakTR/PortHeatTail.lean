import OneYTruth.WeakTR.PortHeatStop

/-! Finite tails above the arity remain finite under the row insertion of §5.3. -/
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


def TailAt (b a : Obj A) := ∃ n, mem n (omega A) ∧ Plus b n a

theorem tailAt_low (b₀ : Shown B Γ p) (a₀ : Shown B Γ q) :
    Defined B Γ (fun τ => TailAt (p τ) (q τ)) := by
  refine exObj s ?_
  intro Y Δ π m n z
  exact (Defined.arithmetic s (z.mem (.const _ (omega A)))).and
    (plus_low s (b₀.comp (m.ground B)) z (a₀.comp (m.ground B)))

theorem TailAt.next (p : TailAt b a) (l : Register.Later a v) (o : IsOrd v) : TailAt b v := by
  obtain ⟨_,n,h⟩ := p
  obtain ⟨_,t,m⟩ := Register.next_index n
  have om := member_ord (omega_ord _) m
  obtain ⟨_,q⟩ := plus s (h.le.ord h.ord) om
  obtain rfl := later_same l (h.next s q t om) o q.ord
  exact ⟨_,m,q⟩

theorem TailAt.add (p : TailAt b a) (m : mem k (omega A)) (u : Plus a k v) : TailAt b v := by
  let P k := mem k (omega A) → ∀ v, Plus a k v → TailAt b v
  have low : Wide P := by
    intro X Γ k z
    refine (Defined.arithmetic s (z.mem (.const _ (omega A)))).imp (allObj s ?_)
    intro Y Δ π l v h
    exact (plus_low s (.const _ _) (z.comp (l.ground B)) h).imp (tailAt_low s (.const _ _) h)
  have all : ∀ k, P k := by
    refine Wide.induct s (P:=P) low ?_
    intro k ih n v q
    have ok := member_ord (omega_ord _) n
    rcases at_zero ok with rfl|e
    · exact q.zero_right ▸ p
    obtain ⟨_,l⟩ := precedes n e
    obtain ⟨_,t⟩ := plus s (q.le.ord q.ord) (member_ord ok l.1)
    exact (ih _ l.1 ((omega_ord _).1 _ n _ l.1) _ t).next s (t.next s q l ok) q.ord
  exact all _ m _ u

theorem TailAt.shift (p : TailAt b a) (m : mem k (omega A)) (l : mem b r)
    (u : ShiftRow r k a v) : TailAt b v := by
  let P n := mem n (omega A) → ∀ a v, Plus b n a → ShiftRow r k a v → TailAt b v
  have low : Wide P := by
    intro X Γ n z
    refine (Defined.arithmetic s (z.mem (.const _ (omega A)))).imp (allObj s ?_)
    intro Y Δ π t a h
    refine allObj s ?_
    intro Z Θ ρ g v j
    exact (plus_low s (.const _ _) (z.comp ((t.trans g).ground B)) (h.comp (g.ground B))).imp
      ((shiftRow_low s (.const _ _) (.const _ _) (h.comp (g.ground B)) j).imp
        (tailAt_low s (.const _ _) j))
  rcases u with ⟨_,rfl⟩|⟨_,_,w,o₀,q,z⟩
  · exact p
  have ok := member_ord (omega_ord _) m
  have o := w.le.ord w.ord
  have pos := Le.up (at_zero (member_ord o l)).symm o l
  have all : ∀ n, P n := by
    refine Wide.induct s (P:=P) low ?_
    intro n ih hn a v q t
    rcases SetTree.Build.compare _ _ o q.ord with lt|rfl|lt
    · have ord₀ := member_ord (omega_ord _) hn
      have nz : n ≠ zero A := by
        rintro rfl
        obtain rfl := q.zero_right
        exact SetTree.irrefl _ (o.1 _ l _ lt)
      obtain ⟨_,d⟩ := precedes hn ((at_zero ord₀).resolve_left (Ne.symm nz))
      obtain ⟨_,j⟩ := plus s (q.le.ord q.ord) (member_ord ord₀ d.1)
      obtain ⟨_,h⟩ := ShiftRow.total s o ok pos j.ord
      exact (ih _ d.1 ((omega_ord _).1 _ hn _ d.1) _ _ j h).next s
        (ShiftRow.next s ok h t (j.next s q d ord₀) lt o) (t.ord q.ord)
    · obtain rfl := ShiftRow.single s ok t (ShiftRow.up s w o)
      exact TailAt.add s ⟨_,hn,q⟩ m w
    obtain rfl := Slide.below (.inl t) o lt
    exact ⟨_,hn,q⟩
  obtain ⟨_,n,h⟩ := p
  exact all _ n _ _ h (.inr ⟨_,_,w,o₀,q,z⟩)

#print axioms TailAt.shift

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
