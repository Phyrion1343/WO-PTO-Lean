import OneYTruth.WeakTR.PortRightMountLow

/-! Retain a matched diagram and all its prices while a separate final segment is consumed. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

omit s [Nonempty R] [Nonempty O] in
theorem Topped.keep (p : Topped ht₀ M ι₀ K D J d p₀ f l₀ a)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (t : Le a u) : Topped ht₀ M ι₁ K D J d p₀ f l₀ a := by
  obtain ⟨mt₀,w,b⟩ := p
  have o := member_ord (numeral_ord _ _) fr.fin.1
  have bound := fun i y c => t.down o (b i y c)
  refine ⟨⟨mt₀.frm,mt₀.single,?_,mt₀.all,mt₀.order,?_,?_⟩,
    ⟨w.single,?_,w.charge,w.cover⟩,b⟩
  · intro i a p
    exact ⟨(mt₀.ends p).1,(mt₀.ends p).2.1,fr.kept (bound _ _ p)⟩
  · intro i a b p
    exact (fr.leg (bound _ _ p)).symm.trans (mt₀.bottom p)
  · intro i a p
    obtain ⟨_,_,_,_,z,b,l,t,v,q⟩ := mt₀.rows p
    refine ⟨_,_,_,_,z,b,l,fr.stats (bound _ _ p) t,v,?_⟩
    intro r y u
    rcases q _ _ u with ⟨i,j,k,c⟩|⟨_,_,rfl,w,c⟩
    · exact .inl ⟨i,j,k,(fr.leg (bound _ _ p)).mp c⟩
    exact .inr ⟨_,_,rfl,w,(fr.leg (bound _ _ p)).mp c⟩
  intro x y v
  obtain ⟨_,_,_,_,rfl,d,q,h,l⟩ := w.read v
  exact ⟨_,_,_,_,rfl,d,q,h.hold fr (l.chain t o),l⟩

omit s [Nonempty R] [Nonempty O] in
theorem Mounted.keep (p : Mounted ht₀ M ι₀ K z a)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (t : Le a u) : Mounted ht₀ M ι₁ K z a := by
  obtain ⟨_,_,_,_,_,_,rfl,v⟩ := p
  exact ⟨_,_,_,_,_,_,rfl,v.keep fr t⟩

theorem Receipt.base_step (v : Receipt ht₀ M ι₀ K (slot A 3) a (width ht₀ A M ι₀) m)
    (book : Ledger ht₀ M t K) (st : Cheapest ht₀ A M ι₀ ι₁)
    (b : GroundBase (ht₀:=ht₀) A M ι₀) (tip : Register.Later u (width ht₀ A M ι₀)) :
    ∃ m', mem m' m ∧ StringAt ht₀ M ι₁ K (slot A 3) a (width ht₀ A M ι₁) m' := by
  rcases v.active s book st.1.1 tip with q|⟨mv,w,l,n⟩
  · exact q
  have z := st.one s book tip mv.paid b
  rw [mv.extent.2.2 z]
  exact ⟨_,l,n.imp_right (fun b => b.hold mv.extent.2.1 (.inr rfl))⟩
#print axioms Receipt.base_step
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
