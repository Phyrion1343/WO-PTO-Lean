import OneYTruth.WeakTR.PortAddresses

/-! A private read keeps the table of origin and consults only the surviving interval, as in §§2.1 and 3.1. -/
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

/-- Payload of a sealed segment. The pivot is in the original absolute coordinates. -/
noncomputable def privateName (t r : Obj A) := pair (tag₁ A) (pair t r)

def Read (f j m z : Obj A) :=
  ∃ k t r v out, Part f j m k (privateName t r) ∧ Clip r m j v ∧
    lookup t (triple m v j) out ∧ z = installed t out

def Covers (f t d r e : Obj A) :=
  ∀ a k, mem (triple a k (privateName t r)) f → Le d a ∧ Le k e

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Read.iff_part (w : Word x y f) (q : Part f j m k (privateName t r)) :
    Read f j a z ↔ a = m ∧ ∃ v out, Clip r m j v ∧ lookup t (triple m v j) out ∧
      z = installed t out := by
  constructor
  · rintro ⟨k',t',r',v,out,h,u,o,p⟩
    obtain ⟨rfl,rfl,l⟩ := w.single _ _ _ _ _ _ _ h q
    obtain ⟨rfl,rfl⟩ := pair_split (pair_split l).2
    exact ⟨rfl,v,out,u,o,p⟩
  rintro ⟨rfl,v,out,u,o,p⟩
  exact ⟨_,_,_,v,out,q,u,o,p⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Read.certified (w : Word x y f) (q : Part f j m k (privateName t r))
    (p : WordAt b d r e) (h : Le d m) (l : Le k e) (c : Accepted J t d r e)
    (u : Read f j a z) : a = m ∧ mem (zero A) m ∧ mem m j ∧ J m z := by
  obtain ⟨rfl,v,out,i,o,rfl⟩ := (Read.iff_part w q).mp u
  have jj := q.2.2.chain l p.right
  have sl : Slice d r e _ v j := ⟨h,q.2.1,jj,i⟩
  exact ⟨rfl,(sl.word p).2.1,q.2.1,c _ _ _ sl _ o⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.same_read (c : Facing L f g) (q : Word d e g)
    (n : ∀ i x, ¬ L i (pair x (privateName t r)))
    (u : Part g j m k (privateName t r)) (p : Read g j a z) : Read f j a z := by
  obtain ⟨rfl,v,out,h,l,rfl⟩ := (Read.iff_part q u).mp p
  exact ⟨_,_,_,v,out,⟨c.common q u.1 n,u.2⟩,h,l,rfl⟩

theorem read_def (f₀ : Shown B Γ p) (j₀ : Shown B Γ q) (m₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Read (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    exact (Defined.and (part_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (j₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (m₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) ((Expr.const _ (tag₁ A)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair (h3.comp ((m4.trans m5).ground B)))))
      (Defined.and (clip_def s (h3.comp ((m4.trans m5).ground B)) (m₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (j₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h4.comp (m5.ground B)))
      (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans (m4.trans m5)).ground B)).entry ((m₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).pair ((h4.comp (m5.ground B)).pair (j₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))) h5))
      (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair h5)))))))

#print axioms Read.certified
#print axioms Facing.same_read
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
