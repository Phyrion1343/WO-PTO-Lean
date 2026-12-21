import OneYTruth.WeakTR.PortAudience

/-! §6.3. Exact domain after a single color change. The earlier sleeping groups stay hidden. -/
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


variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

variable (raw : Frame d₀ p₃ W₂ l₃) (nap : Rest d₀ p₃ W₂ l₃ x k₀ z)
    (sc : SumScale x (slot A (length k₀)) g' d₀)
include raw nap sc

omit wk sc in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rest.other_hidden (ord : Ordinary l₃ x) (last₀ : Register.Later z d₀)
    (chg : Awaken reds x reds') (rows : LocalRows a d₀ W₂ l₃ homes reds)
    (t : Dormant k₀ d₀ p₃ W₂ l₃ reds' v) : mem v x := by
  obtain ⟨y,m,h,n,k⟩ := t
  obtain ⟨hy,ne⟩ := (chg _).mp h
  obtain ⟨ny,ly,_⟩ := rows.2.1 _ (rows.1 _ hy)
  have q := (nap.no_later raw last₀ ny (.inl ly.1)).resolve_right ne
  have nx := (n.1.after raw ((nap.1.2.1.start (member_ord raw.tree.ord last₀.1)).up
    raw.tree.ord last₀.1) (n.1.cut raw ord) q)
  exact k.2.up (member_ord raw.tree.ord ((nap.1.2.1.start
    (member_ord raw.tree.ord last₀.1)).up raw.tree.ord last₀.1)) nx

theorem Woken.audience (au : Audience k₀ D reds d p₀ l₀ d₀ p₃ W₂ l₃)
    (at₀ : D u x) (red : mem x reds) (chg : Awaken reds x reds')
    (rows : LocalRows a d₀ W₂ l₃ homes reds) (last₀ : Register.Later z d₀)
    (clean₀ : MarkAt l₃ x (zero A)) :
    Audience k₀ (AppendMap D u g g') reds' d' p₂ l₂ d₀ p₃ W₂ l₃ := by
  have sp := wk.spine s raw nap sc au.spine at₀
  have ox := member_ord raw.tree.ord (au.spine.ends at₀).2
  have ord : Ordinary l₃ x := .inl (rows.2.1 _ (rows.1 _ red)).2.1.1
  refine ⟨sp,?_,?_⟩
  · intro v
    constructor
    · rintro ⟨i,p⟩
      refine ⟨(sp.ends p).2,fun h => ?_⟩
      have l := nap.other_hidden raw ord last₀ chg rows h
      rcases p with ⟨_,r⟩|⟨_,_,r⟩
      · obtain ⟨_,_,m,n,q⟩ := h
        exact au.not_asleep r ⟨_,_,((chg _).mp m).1,n,q⟩
      exact (offset_suffix s sc).lower r l
    rintro ⟨m,h⟩
    rcases (offset_suffix s sc).cover _ m with n|⟨_,n⟩
    · have off : ¬Dormant k₀ d₀ p₃ W₂ l₃ reds v := by
        rintro ⟨y,_,r,t,q⟩
        exact h ⟨_,_,(chg _).mpr ⟨r,fun e => SetTree.irrefl _ (ox.1 _ n _ (e ▸ q.1))⟩,t,q⟩
      obtain ⟨_,q⟩ := (au.showAt _).mpr ⟨m,off⟩
      exact ⟨_,.inl ⟨(au.spine.lt q at₀).mpr n,q⟩⟩
    obtain ⟨_,r⟩ := wk.add.total _ (sc.bound n).1
    exact ⟨_,.inr ⟨_,r,n⟩⟩
  rintro i v m (⟨n,r⟩|⟨j,p,q⟩) h
  · obtain ⟨_,a⟩ := au.label r h
    exact ⟨_,((wk.keep s).label n).mpr a⟩
  have cl : MarkAt l₃ v (zero A) := by
    rcases (sc.bound q).2.1 with t|rfl
    · exact (nap.1.2.1.empty (member_ord raw.tree.ord last₀.1)
        ⟨t,last₀.2 _ (sc.bound q).2.2⟩).1
    exact clean₀
  obtain rfl := h.unique raw.data.single cl
  exact wk.clean p

#print axioms Woken.audience

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
