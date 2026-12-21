import OneYTruth.WeakTR.PortRightPairReduction

/-! For one group all ordinary columns carry the depth-one price. Every real prefix is payable in the solid diagram. -/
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

variable (at₀ : D v u) (root : D x' x) (pay : Ordinary l₀ u) (hit : Link f j u x)
    (end₀ : Endpoint b homes tickets u j j')
include at₀ root pay hit end₀

omit pos root in
theorem Display.plain_pay (red : mem u reds) : CanPay f' l₁ v j' := by
  have r := (dv.sizes at₀ pay).1 red
  have m := link_place hit
  have h := dv.rows.1 _ red
  have z := (Position.local_iff h).mp (end₀.position dv.bill rs.coords rs.tickets m)
  exact .inl (.inr ⟨r.1,_,r.2,z.pos s dv.raw dv.bill.1 rs.coords rs.tickets h m,
    .inl ((rs.ord s).1 _ rs.above _ (dv.bill.1.boundary rs.coords h m
      ((Endpoint.local_iff h).mp end₀)))⟩)

omit pos in
theorem Display.plain_link : Link f' j' v x' :=
  (dv.links at₀ pay).mpr
    ⟨_,_,hit,end₀.position dv.bill rs.coords rs.tickets (link_place hit),root⟩

theorem Display.plain_seam (t : CutAt f u x j m) (r : Endpoint b homes tickets u m m') :
    CutAt f' v x' j' m' := by
  have q := link_place hit
  have a := r.strict s dv.raw dv.bill rs.coords rs.tickets q end₀ t.1
  refine ⟨a,?_,?_⟩
  · rcases t.2.1 with p|p
    · exact .inl ((dv.at_one s rs pos hit end₀).mpr p)
    have z : Endpoint b homes tickets u (zero A) (zero A) :=
      (Endpoint.fixed rs.coords.base (at_zero rs.coords.base).symm).mpr rfl
    exact .inr (z.strict s dv.raw dv.bill rs.coords rs.tickets
      (q.earlier dv.raw.words (.inl t.1) p) r p)
  intro i l
  obtain ⟨_,n,p⟩ := end₀.segment s dv.raw dv.bill rs.coords rs.tickets q t.1 r l
  exact (dv.links at₀ pay).mpr ⟨_,_,t.2.2 _ n,p,root⟩

theorem Display.plain_list (lst : ListAt f u x j c t) :
    ∃ t', ListAt f' v x' j' c t' ∧ LiftList b homes tickets u t t' := by
  let P k z := ∃ w, lookup t k w ∧ Endpoint b homes tickets u w z
  have low : WRel P := by
    intro X Γ i z l r
    refine exObj s ?_
    intro Y Δ π n w a
    exact (Defined.arithmetic s ((Expr.const _ t).entry (l.comp (n.ground B)) a)).and
      (endpoint_low s (.const _ _) (.const _ _) (.const _ _) (.const _ _) a (r.comp (n.ground B)))
  obtain ⟨d₀,dom⟩ := cuts s (zero A) lst.ord
  obtain ⟨_,l,n⟩ := Register.next_index lst.1
  have fin := SmallSet.sub s (finite_num s n)
    (fun i (h : mem i d₀) => ((dom _).mp h).2.up (member_ord (omega_ord _) n) l.1)
  have all : MapOn P d₀ := by
    intro i u₀
    obtain ⟨_,e⟩ := lst.2.2.1 _ ((dom _).mp u₀)
    have m := (lst.at_index e).2.1
    obtain ⟨_,r⟩ := dv.bill.below dv.raw rs.coords (link_place hit) (.inl m)
    refine ⟨_,⟨_,e,r⟩,?_⟩
    rintro _ ⟨_,p,q⟩
    obtain rfl := lst.2.2.2 e p
    refine q.single dv.bill rs.coords ?_ r
    rcases at_zero (member_ord (hit.pos dv.raw.words).2 m) with h|h
    · exact .inr h.symm
    exact .inl ((link_place hit).earlier dv.raw.words (.inl m) h)
  obtain ⟨t',_,e⟩ := Forest.graph s low fin all
  have eq : LiftList b homes tickets u t t' := by
    intro k v
    exact e.get.trans ⟨And.right,fun p => ⟨(dom _).mpr (lst.at_index p.choose_spec.1).1,p⟩⟩
  refine ⟨_,⟨lst.1,?_,?_,(Exact.total e all).single⟩,eq⟩
  · intro z a
    obtain ⟨_,_,h₀,l,_,p,r⟩ := (e _).mp a
    exact ⟨_,_,h₀,(dom _).mp l,dv.plain_seam s rs pos at₀ root pay hit end₀ (lst.at_index p).2 r⟩
  intro i p
  exact ((Exact.total e all).2 _ ((dom _).mpr p)).exists

#print axioms Display.plain_list

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
