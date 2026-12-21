import OneYTruth.WeakTR.PortWeightRename

/-! If two sorted sums have matching prefixes, one last old term dominates an arbitrary smaller new suffix. -/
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

theorem drop_at (bk : Bank op T (zero A) cap) (p : Valid C₀ d T)
    (q : Valid C₁ e T) (nd : mem d (omega A)) (ne : mem e (omega A))
    (l : Sum op C₀ d x) (rr : Sum op C₁ e y) (cut : mem i d) (lim : Le v e)
    (match₀ : Matches D C₀ C₁ i v) (old : C₀ i j)
    (low : ∀ k, mem k e → Le v k → ∀ z, C₁ k z → mem z j) : mem y x := by
  obtain ⟨_,r,x₀⟩ := l
  obtain ⟨_,t,y₀⟩ := rr
  have o := member_ord (omega_ord _) nd
  have o' := member_ord (omega_ord _) ne
  obtain ⟨a,l⟩ := r.at_cut s nd (.inl cut)
  obtain ⟨b,m⟩ := t.at_cut s ne lim
  have u := match₀.agree s bk (p.cut (.inl cut) o) (below_finite (.inl cut) nd)
    (below_finite lim ne) (r.cut (.inl cut) o) (t.cut lim o') l m
  subst b
  obtain ⟨v,w,n⟩ := Register.next_index (below_finite (.inl cut) nd)
  have le := Prices.later_le w o cut (member_ord (omega_ord _) n)
  obtain ⟨b,r',p'⟩ := r.next _ _ cut n w _ l
  obtain ⟨_,h,k⟩ := p'.resolve_left (fun z => z.1 _ old)
  obtain rfl := p.single cut old h
  have bound := t.smaller s bk q ne lim m y₀ (p.small cut old) k low
  exact (r.mono s bk p nd le r' x₀).down
    (member_ord bk.cap (r.bound s nd bk p (.inr rfl) x₀)) bound

def LowTerm (C₀ : Class₂ A) (g t j i : Obj A) :=
  mem i t ∧ ∃ z, Sorted C₀ g i z ∧ mem z j

theorem lowTerm_def (c : WRel C₀) (g₀ : Shown B Γ p) (t₀ : Shown B Γ q) (j₀ : Shown B Γ l) (i₀ : Shown B Γ α) :
    Defined B Γ (fun τ => LowTerm C₀ (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Defined.arithmetic s (i₀.mem t₀))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (sorted_low s c (g₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
        (Defined.arithmetic s (h1.mem (j₀.comp (m1.ground B)))))))


theorem Terms.threshold (ts : Terms C₀ d T) (idx : Positions d (AheadOf C₀) g t)
    (oj : IsOrd j) : ∃ v, Le v t ∧ ∀ i z, mem i t → Sorted C₀ g i z → (mem i v ↔ ¬mem z j) := by
  have ot := idx.ordinal (ts.order s)
  by_cases h : ∃ i, LowTerm C₀ g t j i
  · obtain ⟨v,m,u⟩ := h
    obtain ⟨v,_,⟨n,z,⟨a,p,r⟩,l⟩,min⟩ := Wide.minimal s (P:=LowTerm C₀ g t j)
      (lowTerm_def s ts.valid.low (.const _ _) (.const _ _) (.const _ _))
      ⟨v,member_ord ot m,m,u⟩
    refine ⟨v,.inl n,?_⟩
    rintro i w ni ⟨b,q,k⟩
    refine ⟨fun u y => min _ u ⟨ni,_,⟨_,q,k⟩,y⟩,fun u => ?_⟩
    rw [idx.lt (ts.order s) q p,ts.by_mark k r]
    have ow := member_ord ts.ord (ts.valid.small (idx.domain.domain q) k)
    rcases SetTree.Build.compare _ _ (member_ord ts.ord (ts.valid.small (idx.domain.domain p) r)) ow with a|rfl|a
    · exact .inl a
    · exact (u l).elim
    exact (u (oj.1 _ l _ a)).elim
  refine ⟨t,.inr rfl,fun i z n p => iff_of_true n (fun m => h ⟨_,n,z,p,m⟩)⟩

#print axioms Terms.threshold
#print axioms drop_at

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
