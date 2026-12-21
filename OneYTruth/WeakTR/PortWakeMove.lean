import OneYTruth.WeakTR.PortWakeInput

/-! §6.3. A genuine locked move exposes the entire sleeping packet in one step. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

theorem Display.opening (locked : LockedAssertion s A k₀)
    (record₀ : SimpleRecord b (Diagram d p₀ f l₀)) (first : mem (zero A) reds)
    (head : StandardHead b w) (look : lookup f (zero A) w)
    (bad : Bad (LockedPlay J b) (Diagram d p₀ f l₀))
    (tip : Bare d p₀ l₀ z) (asleep : Dormant k₀ d p₀ f l₀ reds z) :
    ∃ (L : Class₂ A), ∃ reds' e' p₂ W₁ l₂, mem (zero A) reds' ∧
      Display op cost k₀ L b bound Θ₀ cap d p₀ f l₀ homes reds' tickets e' p₂ W₁ l₂ ∧
      LockedPlay K bound (Diagram e p₁ f' l₁) (Diagram e' p₂ W₁ l₂) ∧
      (∃ j, L j z) := by
  obtain ⟨x,r,nap,_,clean⟩ := asleep.tip tip dv.raw
  have ne : x ≠ zero A := by
    rintro rfl
    obtain ⟨_,_,_,_,eq,m⟩ := record₀.2.1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact Rest.no_root s rs.old rs.index locked nap dv.raw
      (dv.rows.2.1 _ (dv.rows.1 _ r)).2.1.1 look head pos m bad tip.1
  obtain ⟨_,_,_,_,_,eq,_,_,_,_,all⟩ := record₀.1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨n,l,_⟩ := dv.rows.2.1 _ (dv.rows.1 _ r)
  obtain ⟨_,link⟩ := all x n ne
  obtain ⟨u,p⟩ := dv.audience.ordinary dv.raw n (.inl l.1)
  have vis := dv.visible s rs pos
  have last₀ := dv.audience.end_at vis p nap r tip.1
  have t := dv.audience.bare_of s vis dv.raw p last₀ clean
  obtain ⟨_,_,_,_,q,sol,adr,len,pe,ec,pad,sz,co⟩ := dv.input s rs pos p r link
  obtain ⟨_,_,_,_,_,_,_,g,_,_,_,_,wk,step⟩ :=
    rs.activate s locked vis q sol adr len pe ec pad t
  obtain ⟨g',sc⟩ := nap.1.2.1.offset s dv.raw.tree.ord tip.1
  obtain ⟨_,chg⟩ := awaken s reds x
  have out := wk.display s nap sc dv p r tip.1 chg sz co rs.coords rs.tickets pos last₀
    (clean _ (.refl _ _))
  have rt := (nap.1.2.1.indexed (member_ord dv.raw.tree.ord tip.1.1) sc
    (Nat.lt_succ_self _)).1
  obtain ⟨_,v⟩ := wk.add.total _ (sc.bound rt).1
  exact ⟨_,_,_,_,_,_,(chg _).mpr ⟨first,Ne.symm ne⟩,out,step,_,.inr ⟨_,v,rt⟩⟩

#print axioms Display.opening

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
