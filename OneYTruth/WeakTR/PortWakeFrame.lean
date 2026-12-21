import OneYTruth.WeakTR.PortWakeChains

/-! §6.3. A legal locked move, with the answer chosen at the current endpoint. -/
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

variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

theorem Woken.frame (tip : Register.Later u d) : Frame d' p₂ f' l₂ := by
  have tab := wk.tables s
  have sf := offset_suffix s wk.add
  have rep := wk.old_part s
  have all (v x j) (q : Link f' j v x) :
      mem v d' ∧ mem x v ∧ Meets f' j v x ∧ Trace (lookup p₂) v x ∧
        ∃ r, Capacity f' l₂ x r ∧ Le j r := by
    have n := tab.full.domain (Exists.choose_spec q).1
    refine ⟨n,?_⟩
    rcases sf.cover _ n with l|⟨i,m⟩
    · have h : Stay u v v := ⟨l,rfl⟩
      exact ⟨rep.prior wk.src h q,rep.meets s wk.src h q,rep.path s wk.src tab h q,
        rep.capacity wk.src h q⟩
    by_cases a : i = zero A
    · subst i
      obtain rfl := sf.single m wk.first
      exact wk.head_chains s tip q
    exact wk.new_chains s m a q
  refine ⟨tab.size,tab.edges,tab.tree,tab.full,tab.data,tab.words,
    fun _ _ _ q => ⟨(all _ _ _ q).1,(all _ _ _ q).2.1⟩,
    fun _ _ _ q => (all _ _ _ q).2.2.1,fun _ _ _ q => (all _ _ _ q).2.2.2.1,
    fun _ _ _ q => (all _ _ _ q).2.2.2.2,?_⟩
  intro v n
  rcases sf.cover _ n with h|⟨_,h⟩
  · exact wk.old_point s h
  exact wk.point s h

omit wk
open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.activate (locked : LockedAssertion s A k₀) (src : Frame d p₀ f l₀)
    (look : lookup f u h) (sol : Kind l₀ u (solid A)) (adr : Link f (tag₁ A) u x)
    (word : Word (zero A) bound h) (pos : mem (zero A) e) (coord : mem e cap)
    (pad : ∀ j, Span e bound j → AtPos h j (star A)) (tip : Bare d p₀ l₀ u) :
    ∃ c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂,
      Woken k₀ d p₀ f l₀ u h bound e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂ ∧
      LockedPlay K bound (Diagram d p₀ f l₀) (Diagram d' p₂ f' l₂) := by
  obtain ⟨v,_,_,_,un,⟨c,t₀,t₁,p₁,W₁,l₁,rfl,cfg⟩,_,_,ins,act⟩ :=
    rs.wake_pay s locked src look sol adr word pos coord pad
  obtain ⟨_,_,_,_,g,d',_,p₂,f',l₂,eq,_,sc,old,rfl,pe,pl,pw⟩ := ins
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain rfl := src.full.single old look
  have wk := Woken.mk src look word (.inl ((rs.ord s).1 _ rs.above _ coord)) un cfg
    (scale_iff.mp sc) pe pl pw
  have no : u ≠ zero A := by
    rintro rfl
    exact SetTree.zero _ _ (src.prior _ _ _ adr).2
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,wk,⟨_,_,_,_,rfl,wk.frame s tip.1⟩,
    _,_,_,_,rfl,src,.inr ⟨_,tip,fun t => no t.2,.inr act⟩⟩

#print axioms Woken.frame
#print axioms Reserve.activate

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
