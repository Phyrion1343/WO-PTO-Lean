import OneYTruth.WeakTR.PortWeightValue

/-! Interpret (8) on the current bottom forest, allowing a cut before a terminal g. -/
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

/-- In a red working f, each direct g belongs to that very owner.
The cutoff d can also be the deleted last column, for the price w⁻. -/
def DirectG (d p l i j m : Obj A) :=
  mem j d ∧ lookup p j i ∧ lookup l j (pair (chipG A) m)

def Fee (op : Class₂ A) (d p l i w : Obj A) :=
  Weight op (DirectG d p l i) w

theorem directG_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (i₀ : Shown B Γ α) (j₀ : Shown B Γ β) (m₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => DirectG (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (Defined.arithmetic s (j₀.mem d₀))
    (Defined.and (Defined.arithmetic s (p₀.entry j₀ i₀))
    (Defined.arithmetic s (l₀.entry j₀ ((Expr.const _ (chipG A)).pair m₀)))))


variable (src : Frame e p₀ f l₀) (mrk : MarkedBy e l₀ T)
include src mrk

theorem direct_terms (k : Le d e) (i : Obj A) :
    ∃ a, Terms (DirectG d p₀ l₀ i) a T := by
  let C := DirectG d p₀ l₀ i
  have low : WRel C := directG_low s (.const _ d) (.const _ p₀) (.const _ l₀) (.const _ i)
  have test : Wide (fun j => ∃ m, C j m) := by
    intro X Γ j h
    refine exObj s ?_
    intro Y Δ π q z t
    exact low (h.comp (q.ground B)) t
  obtain ⟨a,fin,dom⟩ := SmallSet.select s (S:=fun j => ∃ m, C j m) test
    (finite_num s (below_finite k src.size))
  refine ⟨a,⟨low,?_,?_⟩,fin,fun j => (dom j).trans
    (and_iff_right_of_imp (fun ⟨_,t⟩ => t.1)),?_,mrk.1⟩
  · exact fun _ _ _ _ a b => (pair_split (src.data.single a.2.2 b.2.2)).2
  · exact fun _ _ _ c => mrk.2.2 _ _ (k.down src.tree.ord c.1) ⟨_,c.2.2⟩
  exact fun _ n => member_ord (k.ord src.tree.ord) ((dom _).mp n).1

variable (bk : Bank op T (zero A) cap)
include bk

theorem fee_exists (k : Le d e) (i : Obj A) : ∃ w, Fee op d p₀ l₀ i w := by
  obtain ⟨d',ts⟩ := direct_terms s src mrk k i
  exact ts.weight s bk mrk.2.1

theorem fee_small (k : Le d e) (m : Fee op d p₀ l₀ i w) :
    mem (zero A) w ∧ mem w cap := by
  obtain ⟨_,ts⟩ := direct_terms s src mrk k i
  exact ts.limits s bk mrk.2.1 m

theorem fee_single (k : Le d e) (p : Fee op d p₀ l₀ i w) (q : Fee op d p₀ l₀ i v) :
    w = v := by
  obtain ⟨_,ts⟩ := direct_terms s src mrk k i
  exact ts.unique_weight s bk p q

theorem fee_consume (tip : Register.Later u e) (ed : lookup p₀ u i)
    (g₀ : Kind l₀ u (chipG A)) (p : Fee op e p₀ l₀ i w) (q : Fee op u p₀ l₀ i v) :
    mem v w := by
  obtain ⟨d',ts⟩ := direct_terms s src mrk (.inr rfl) i
  obtain ⟨e',us⟩ := direct_terms s src mrk (.inl tip.1) i
  let E := DirectG u p₀ l₀ i
  have m : Pairs (fun x y => (∃ j, E x j) ∧ x = y) (DirectG e p₀ l₀ i) E d' e' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro X Γ x y h k
      refine Defined.and ?_ (Defined.arithmetic s (h.eq k))
      refine exObj s ?_
      intro Y Δ π l z q
      exact us.valid.low (h.comp (l.ground B)) q
    · rintro x y ⟨⟨j,a⟩,rfl⟩
      exact ⟨(ts.exactDom _).mpr ⟨_,src.tree.ord.1 _ tip.1 _ a.1,a.2⟩,
        (us.exactDom _).mpr ⟨_,a⟩⟩
    · rintro x y x' y' ⟨_,rfl⟩ ⟨_,rfl⟩
      rfl
    rintro x y j ⟨⟨_,a⟩,rfl⟩
    exact ⟨fun b => ⟨a.1,b.2⟩,fun b => ⟨src.tree.ord.1 _ tip.1 _ a.1,b.2⟩⟩
  obtain ⟨z,h⟩ := g₀
  refine m.drop_weight s ts bk us ⟨tip.1,ed,h⟩ ?_ ?_ p q
  · intro k n r
    obtain ⟨_,a⟩ := (ts.exactDom _).mp n
    exact ⟨_,⟨_,(tip.2 _ a.1).resolve_right r,a.2⟩,rfl⟩
  exact fun _ _ a _ => ⟨_,⟨⟨_,a⟩,rfl⟩,a.1⟩

#print axioms fee_consume
#print axioms fee_exists

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
