import OneYTruth.WeakTR.PortSingleCode

/-! All tail prices are strictly below 1 plus the length of the work ranking. A bad diagram would persist within this fixed bound. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
def Live (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (K : Class₂ A) (z : Obj A) :=
  ∃ i, Bad (Work ht₀ A M) (num A i) ∧ GroundBase (ht₀:=ht₀) A M i ∧ ResultBoard ht₀ M i K z

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem live_wide (book : Ledger ht₀ M t K) : Wide (Live ht₀ M K) := by
  intro X Γ x x₀
  refine Defined.exN ?_
  intro Y Δ π h j u
  have y := plain s u
  refine (Bad.wide s (J:=Work ht₀ A M) (work_low s ht₀ A M) (Expr.num A u)).and
    ((ground_base_def s ht₀ M A y).and ?_)
  have q : Defined B Δ (fun v => Mounted ht₀ M (j v) K (x (π v)) (width ht₀ A M (j v))) := by
    refine (y.apply (widthNo ht₀ M)).use (P:=fun v k =>
      Mounted ht₀ M (j v) K (x (π v)) (num A k)) ?_
    intro Z Θ ρ k f a
    exact mounted_def s ht₀ M (y.comp f) book.wide (x₀.comp ((h.trans f).ground B)) (Expr.num A a)
  exact q.congr (fun _ => (result_iff s).symm)


theorem Board.bounded (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
    (book : Ledger ht₀ M t K) (lim : Plus (tag₁ A) t m)
    (o : IsOrd top) (k : mem m top) : BoundedMarks top (Diagram d p₀ f l₀) := by
  have h := o.1 _ k _ (lim.le.down lim.ord (z_one A))
  refine BoundedMarks.unpack.mpr ⟨o,h,?_⟩
  intro i w n p
  by_cases z : w = zero A
  · exact z.symm ▸ h
  obtain ⟨_,q⟩ := bd.mt.all _ n
  obtain ⟨_,_,v⟩ := bd.stock.opened q p z
  obtain ⟨_,_,v₀,r,⟨_,_,_,_,_,_,_,_,_,_,a,plus₀⟩,_⟩ := bd.stock.ticket v
  obtain rfl := bd.mt.inj q v₀
  obtain rfl := p.unique bd.mt.frm.data.single r
  exact o.1 _ k _ (sum_lt s book.ord plus₀ lim (book.valid _ _ a).2.2)

theorem persists (book : Ledger ht₀ M t K) (lim : Plus (tag₁ A) t m)
    (o : IsOrd top) (k : mem m top) :
    Persists (SingleRun top) (Live ht₀ M K) := by
  rintro _ ⟨i,b,q,_,_,_,_,_,_,low,tab,rfl,bd⟩
  obtain ⟨j,st⟩ := cheapest s b
  have lt := st.1.2.1
  obtain ⟨scene,nums,cl⟩ := SetTree.closed (omega A)
  obtain ⟨_,mv,_,_,_,_,_,_,l,u,rfl,bd'⟩ := bd.turn s low tab cl nums book st q lt
  have z := (numeral_ord _ _).1 _ lt _ ((slot_lt A 0 4).mpr (by decide))
  obtain ⟨_,tip⟩ := precedes (full _ _) z
  have fr := frozen_size ht₀ st.1.1 tip
  have ground := q.keep fr (Le.down (tip.2 _ lt) (member_ord (numeral_ord _ _) tip.1)
    ((slot_lt A 3 4).mpr (by decide)))
  exact ⟨_,⟨mv,bd.bounded s book lim o k,bd'.bounded s book lim o k⟩,
    _,st.2.1,ground,_,_,_,_,_,_,l,u,rfl,bd'⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
