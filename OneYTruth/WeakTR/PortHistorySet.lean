import OneYTruth.WeakTR.PortMirrorCode

/-! The countable parameter used by the history argument for the static lemma. -/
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

/-- The two possible requests to the history set. The second must be made
from the actual final state of the current history. -/
def EntryRequest (J K : Class₂ A) (i x y : Obj A) :=
  (i = tag₀ A ∧ J (tag₁ A) y) ∨ (i = tag₁ A ∧ K x y)

def EntryQuery (J K : Class₂ A) (lib base h y : Obj A) :=
  ∃ i x u v e q w t, h = pair i (pair x (pair u (pair v (Diagram e q w t)))) ∧
    EntryRequest J K i x y ∧ MirrorEnd lib base u v e q w t y

theorem entryQuery_low (j : WRel J) (k : WRel K) (lib base : Obj A) :
    WRel (EntryQuery J K lib base) := by
  intro X Γ h y h₀ y₀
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
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    refine exObj s ?_
    intro X7 C7 π7 m7 v7 h7
    refine exObj s ?_
    intro X8 C8 π8 m8 v8 h8
    exact (Defined.and (Defined.arithmetic s ((h₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8)))))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))).ground B)).pair ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans m8)))).ground B)).pair ((h4.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)).pair ((h5.comp ((m6.trans (m7.trans m8)).ground B)).pair ((h6.comp ((m7.trans m8).ground B)).pair ((h7.comp (m8.ground B)).pair h8)))))))))
      (Defined.and (Defined.or (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8)))))).ground B)).eq (Expr.const _ (tag₀ A))))
          (j (Expr.const _ (tag₁ A)) (y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B))))
        (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8)))))).ground B)).eq (Expr.const _ (tag₁ A))))
          (k (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))).ground B)) (y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B)))))
      (mirrorEnd_low s lib base (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans m8)))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)) (h5.comp ((m6.trans (m7.trans m8)).ground B)) (h6.comp ((m7.trans m8).ground B)) (h7.comp (m8.ground B)) h8 (y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B))))))

structure Histories (J K : Class₂ A) (lib base scene hist : Obj A) : Prop where
  closed : SetTree.Closed hist
  numbers : mem (omega A) hist
  sub : ∀ x, mem x scene → mem x hist
  choose : ∀ h, mem h hist → (∃ y, EntryQuery J K lib base h y) →
    ∃ y, mem y hist ∧ EntryQuery J K lib base h y

theorem histories (j : WRel J) (k : WRel K) (lib base scene : Obj A) :
    ∃ hist, Histories J K lib base scene hist := by
  obtain ⟨b,c,p,t⟩ := hull s (J:=EntryQuery J K lib base)
    (entryQuery_low s (J:=J) (K:=K) j k lib base) (pair (omega A) scene)
  obtain ⟨n,o⟩ := parts c p
  exact ⟨b,c,n,fun _ l => c.trans _ o _ l,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bill.current_mem (p : Bill K scene g h a x m n₀) : mem x scene := by
  obtain ⟨_,_,l,v,_⟩ := p
  exact l.1.in_set v.1

variable {hist : Obj A}
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Histories.select (w : Histories J K lib base scene hist)
    (st : mem (Diagram e p₁ f' l₁) scene)
    (c : mem i hist) (p : mem x hist) (t : mem u hist) (r : mem v hist)
    (req : EntryRequest J K i x y) (en : MirrorEnd lib base u v e p₁ f' l₁ y) :
    ∃ z, mem z hist ∧ EntryRequest J K i x z ∧ MirrorEnd lib base u v e p₁ f' l₁ z := by
  have n := w.closed.pair c (w.closed.pair p (w.closed.pair t (w.closed.pair r (w.sub _ st))))
  obtain ⟨z,l,_,_,_,_,_,_,_,_,eq,b⟩ := w.choose _ n ⟨y,_,_,_,_,_,_,_,_,rfl,req,en⟩
  obtain ⟨rfl,eq1⟩ := pair_split eq
  obtain ⟨rfl,eq2⟩ := pair_split eq1
  obtain ⟨rfl,eq3⟩ := pair_split eq2
  obtain ⟨rfl,eq4⟩ := pair_split eq3
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq4
  exact ⟨z,l,b⟩

#print axioms histories
#print axioms Histories.select
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
