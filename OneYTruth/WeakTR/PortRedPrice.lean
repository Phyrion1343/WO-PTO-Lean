import OneYTruth.WeakTR.PortWeightRewrite

/-! §5.3, (10)–(11). A red price depends only on the old paying chip. The observer in the strict cone can have either local color. -/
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

/-- The f at i belongs to x, lies beyond the sleeping prefix ending at z,
and is either later than y or a strict bottom ancestor of y. -/
def Due (d p l x z y i : Obj A) :=
  mem i d ∧ mem z i ∧ lookup p i x ∧ Kind l i (chipF A) ∧
    (mem y i ∨ Under (lookup p) y i)

def PaysFor (op : Class₂ A) (d p l x z y m : Obj A) :=
  ∀ i w, Due d p l x z y i → Fee op d p l i w → Le w m

def RedPrice (op : Class₂ A) (p l u m : Obj A) :=
  (Kind l u (chipF A) ∧ m = zero A) ∨
  (Kind l u (chipG A) ∧ ∃ i, lookup p u i ∧ Fee op u p l i m)

variable (src : Frame d p₀ f l₀) (mrk : MarkedBy d l₀ T) (bk : Bank op T (zero A) cap)
    (fire : Firing d p₀ f l₀ u x c)
include src mrk bk fire

theorem red_price : ∃ m, RedPrice op p₀ l₀ u m ∧ mem m cap := by
  rcases fire.2.1 with ⟨h,_⟩|⟨h,i,e,_⟩
  · exact ⟨_,.inl ⟨h,rfl⟩,bk.start⟩
  obtain ⟨w,q⟩ := fee_exists s src mrk bk (.inl fire.1.1.1) i
  exact ⟨w,.inr ⟨h,_,e,q⟩,(fee_small s src mrk bk (.inl fire.1.1.1) q).2⟩

theorem red_strict (nap : Rest d p₀ f l₀ x k₀ z) (after : mem z u)
    (ny : mem y d) (cone : Interior f l₀ c x y)
    (price : RedPrice op p₀ l₀ u m) (charged : PaysFor op d p₀ l₀ x z y t)
    (ot : IsOrd t) : mem m t := by
  have tip := fire.1.1
  have uy := (tip.2 _ ny).resolve_right
    (Ne.symm (Ordinary.off_chip src.data.single cone.1.1 fire.2.1.chip))
  have lt (i) (q : Due d p₀ l₀ x z y i) :
      ∃ w, Fee op d p₀ l₀ i w ∧ mem (zero A) w ∧ Le w t := by
    obtain ⟨w,h⟩ := fee_exists s src mrk bk (.inr rfl) i
    exact ⟨_,h,(fee_small s src mrk bk (.inr rfl) h).1,charged _ _ q h⟩
  rcases price with ⟨h,rfl⟩|⟨h,i,ed,v⟩
  · rcases fire.2.1 with ⟨_,e,_⟩|⟨a,_⟩
    · obtain ⟨_,_,p,q⟩ := lt _ ⟨tip.1,after,e,h,.inl uy⟩
      exact q.down ot p
    exact (tag₀₁ A (pair_split (Kind.unique src.data.single h a)).2).elim
  rcases fire.2.1 with ⟨a,_⟩|⟨_,j,p,k,e,_⟩
  · exact (tag₀₁ A (pair_split (Kind.unique src.data.single a h)).2).elim
  obtain rfl := src.tree.single ed p
  have ni := src.tree.inside _ _ tip.1 ed
  have zi := nap.1.after src ni (nap.1.2.2 _ _ tip.1 after ed) (src.tree.back ni e)
  have r : mem y i ∨ Under (lookup p₀) y i := by
    rcases SetTree.Build.compare _ _ (member_ord src.tree.ord ny) (member_ord src.tree.ord ni)
      with a|a|a
    · exact .inl a
    · exact (Ordinary.off_chip src.data.single cone.1.1 (.inl k) a.symm).elim
    exact .inr ⟨src.tree.edge_interval s tip.1 ed (.inl uy) (.inl a),a⟩
  obtain ⟨_,q,_,w⟩ := lt i ⟨ni,zi,e,k,r⟩
  exact w.down ot (fee_consume s src mrk bk tip ed h q v)

#print axioms red_strict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
