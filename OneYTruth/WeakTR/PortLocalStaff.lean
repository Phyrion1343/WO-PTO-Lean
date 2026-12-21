import OneYTruth.WeakTR.PortLocalStart

/-! §4.1. Record the actual sleeping prefixes. A non-sleeping direct red g must be a bottom leaf. -/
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


def Dormant (n : ℕ) (d p f l reds v : Obj A) :=
  ∃ x z, mem x reds ∧ Rest d p f l x n z ∧ Span x z v

def WorkingG (d p l x z i : Obj A) :=
  mem i d ∧ mem z i ∧ Kind l i (chipG A) ∧ ViaG (lookup p) l i x

def Staff (n : ℕ) (d p f l reds : Obj A) :=
  ∀ x, mem x reds → ∃ z, Rest d p f l x n z ∧
    ∀ i, WorkingG d p l x z i → Leaf (lookup p) d i

theorem dormant_low (n : ℕ) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (r₀ : Shown B Γ β) (v₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Dormant n (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (r₀.comp ((m1.trans m2).ground B))))
      (Defined.and (rest_def s n (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (f₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (span_def s (h1.comp (m2.ground B)) h2 (v₀.comp ((m1.trans m2).ground B))))))

theorem workingG_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (z₀ : Shown B Γ β) (i₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => WorkingG (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (Defined.arithmetic s (i₀.mem d₀))
    (Defined.and (Defined.arithmetic s (z₀.mem i₀))
    (Defined.and (kind_def s l₀ i₀ (Expr.const _ (chipG A)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
        (Defined.and (kind_def s (l₀.comp (m1.ground B)) h1 (Expr.const _ (chipF A)))
        (Defined.and (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry h1 (x₀.comp (m1.ground B))))
        (kind_def s (l₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) (Expr.const _ (normal A))))))))))

theorem staff_low (n : ℕ) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (r₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Staff n (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        exact (Defined.and (rest_def s n (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (f₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
          (by
            refine allObj s ?_
            intro X3 C3 π3 m3 v3 h3
            exact (Defined.imp (workingG_low s (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3)
              (by
                refine allObj s ?_
                intro X4 C4 π4 m4 v4 h4
                exact (Defined.imp (Defined.arithmetic s (h4.mem (d₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
                  ((Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry h4 (h3.comp (m4.ground B))))).neg))))))))


section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Nap.end_unique (t : Nap p₀ l₀ r k₀ v) (u : Nap p₀ l₀ r k₀ w)
    (o : IsOrd v) (o' : IsOrd w) : v = w := by
  induction k₀ generalizing v w with
  | zero => exact Eq.trans t (Eq.symm u)
  | succ n ih =>
    obtain ⟨_,_,_,t,a,b,c,_⟩ := t
    obtain ⟨_,_,_,u,a',b',c',_⟩ := u
    have q := member_ord o c.1
    have q' := member_ord o' c'.1
    have j := member_ord q b.1
    have j' := member_ord q' b'.1
    obtain rfl := ih t u (member_ord j a.1) (member_ord j' a'.1)
    obtain rfl := later_same a a' j j'
    obtain rfl := later_same b b' q q'
    exact later_same c c' o o'

theorem Staff.leaf (st : Staff k₀ d p₀ f l₀ reds) (src : Frame d p₀ f l₀)
    (red : mem x reds) (nap : Rest d p₀ f l₀ x k₀ z)
    (u : WorkingG d p₀ l₀ x z i) : Leaf (lookup p₀) d i := by
  obtain ⟨_,p,t⟩ := st _ red
  obtain rfl := p.1.2.1.end_unique nap.1.2.1 (member_ord src.tree.ord p.1.1)
    (member_ord src.tree.ord nap.1.1)
  exact t i u

theorem Staff.wake (st : Staff k₀ d p₀ f l₀ reds) (w : Awaken reds x reds') :
    Staff k₀ d p₀ f l₀ reds' := fun _ r => st _ ((w _).mp r).1

theorem Dormant.off (n : Dormant k₀ d p₀ f l₀ reds v) (src : Frame d p₀ f l₀) :
    ¬Ordinary l₀ v := by
  obtain ⟨_,_,_,r,m⟩ := n
  exact r.1.off src m

theorem Dormant.tip (n : Dormant k₀ d p₀ f l₀ reds u) (tip : Bare d p₀ l₀ u) (src : Frame d p₀ f l₀) :
    ∃ x, mem x reds ∧ Rest d p₀ f l₀ x k₀ u ∧ mem x u ∧
      ∀ i, Trace (lookup p₀) x i → MarkAt l₀ i (zero A) := by
  obtain ⟨x,z,r,l,m⟩ := n
  have q := (l.at_tip tip).resolve_left (fun h => SetTree.irrefl _ (m.2.up
    (member_ord src.tree.ord tip.1.1) h))
  obtain ⟨rfl,_,h⟩ := q
  exact ⟨_,r,l,m.1,h⟩
end

#print axioms Staff.leaf
#print axioms Dormant.tip

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
