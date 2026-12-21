import OneYTruth.WeakTR.PortWeightCut

/-! Strict drop when the last red g disappears or splits into any finite number of smaller marked copies. -/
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
def Band (D : Class₂ A) (a b i j : Obj A) := D i j ∧ mem i a ∧ mem j b

theorem Pairs.prefixes (pr : Pairs D C₀ C₁ d e)
    (left : ∀ i z, mem i a → C₀ i z → ∃ j, D i j ∧ mem j b)
    (right : ∀ j z, mem j b → C₁ j z → ∃ i, D i j ∧ mem i a) :
    Matches (Band D a b) C₀ C₁ a b := by
  refine ⟨fun i j => (pr.low i j).and ((Defined.arithmetic s (i.mem (.const _ a))).and
    (Defined.arithmetic s (j.mem (.const _ b)))),fun h => h.2,fun h l => pr.lt h.1 l.1,?_,?_,fun h => pr.eq h.1⟩
  · intro i z n t
    obtain ⟨j,u,v⟩ := left _ _ n t
    exact ⟨_,u,n,v⟩
  intro j z n t
  obtain ⟨i,u,v⟩ := right _ _ n t
  exact ⟨_,u,v,n⟩

theorem Pairs.drop (ts : Terms C₀ d T) (us : Terms C₁ e T) (pr : Pairs D C₀ C₁ d e)
    (bk : Bank op T (zero A) cap) (charge : C₀ i j)
    (left : ∀ k, mem k d → k ≠ i → ∃ v, D k v)
    (right : ∀ v z, C₁ v z → ¬mem z j → ∃ k, D k v ∧ mem k i)
    (old : NaturalSum op C₀ x) (new : NaturalSum op C₁ y) : mem y x := by
  obtain ⟨g,t,r,a⟩ := ts.unsort s old
  obtain ⟨h,u,l,b⟩ := us.unsort s new
  have ni := (ts.exactDom i).mpr ⟨_,charge⟩
  obtain ⟨k,p,n⟩ := r.at_point ni
  have oj := member_ord ts.ord (ts.valid.small ni charge)
  obtain ⟨v,lim,cut⟩ := us.threshold s l oj
  have order := ts.order s
  have map₀ := pr.sorted s ts us r l
  refine drop_at s bk (ts.sorted_valid s r) (us.sorted_valid s l)
    (ts.count s r) (us.count s l) a b n lim (map₀.prefixes s ?_ ?_)
    ⟨_,p,charge⟩ ?_
  · rintro i' z m ⟨w,q,c⟩
    have early := (r.lt order q p).mp m
    obtain ⟨o,t₀⟩ := left w (r.domain.domain q)
      (by rintro rfl; exact order.irr _ ni early)
    obtain ⟨j',h',nj⟩ := l.at_point (pr.ends t₀).2
    refine ⟨_,⟨_,_,t₀,q,h'⟩,(cut _ _ nj ⟨_,h',(pr.eq t₀).mp c⟩).mpr ?_⟩
    rcases (ts.by_mark c charge).mp early with u|⟨rfl,_⟩
    · exact fun h => SetTree.irrefl _ (oj.1 _ h _ u)
    exact SetTree.irrefl _
  · rintro j' z m ⟨w,q,c⟩
    have low := (cut _ _ (lim.down (l.ordinal (us.order s)) m) ⟨_,q,c⟩).mp m
    obtain ⟨o,t₀,lt⟩ := right _ _ c low
    obtain ⟨i',h',_⟩ := r.at_point (pr.ends t₀).1
    refine ⟨_,⟨_,_,t₀,h',q⟩,(r.lt order h' p).mpr
      ((ts.by_mark ((pr.eq t₀).mpr c) charge).mpr ?_)⟩
    rcases SetTree.Build.compare _ _ (member_ord us.ord (us.valid.small (l.domain.domain q) c)) oj with t|t|t
    · exact (low t).elim
    · exact .inr ⟨t,lt⟩
    exact .inl t
  intro k' m l' z t'
  by_contra e'
  exact SetTree.irrefl _ (l'.down (member_ord (l.ordinal (us.order s)) m) ((cut _ _ m t').mpr e'))

#print axioms Pairs.drop

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
