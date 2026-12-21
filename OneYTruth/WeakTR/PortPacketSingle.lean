import OneYTruth.WeakTR.PortPacketGood

/-! A single copy at the root preserves words and bottom edges exactly. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem entries_same (p : Entries f d) (q : Entries g d)
    (eq : ∀ i j, mem i d → (lookup f i j ↔ lookup g i j)) : f = g := by
  apply SetTree.ext
  intro z
  rw [p z,q z]
  constructor <;> rintro ⟨i,j,rfl,n,h⟩
  · exact ⟨_,_,rfl,n,(eq i j n).mp h⟩
  exact ⟨_,_,rfl,n,(eq i j n).mpr h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem total_same (p : Total f d) (q : Total g d)
    (eq : ∀ i j, mem i d → lookup f i j → lookup g i j) : f = g := by
  refine entries_same p.1 q.1 (fun i j n => ⟨eq i j n,?_⟩)
  intro h
  obtain ⟨_,k⟩ := (p.2 i n).exists
  obtain rfl := q.single h (eq i _ n k)
  exact k

def RootChange (l t d m : Obj A) :=
  MarkAt t (zero A) m ∧ (∀ i k, mem i d → (Kind l i k ↔ Kind t i k)) ∧
    ∀ i j, mem i d → i ≠ zero A → (lookup l i j ↔ lookup t i j)

theorem root_only (src : Frame d p₀ f l₀) (tgt : Framed y)
    (u : Divide d p₀ f l₀ (zero A) m (zero A) y) :
    ∃ t j, y = Diagram d p₀ f t ∧ mem j m ∧ RootChange l₀ t d j := by
  obtain ⟨ex,_,_,_,_,p,w,t,rfl,pack,ed,wd,lab⟩ := u
  have sm := (packed_iff s).mp pack
  obtain rfl := (zero_size s sm).symm
  have frame := Framed.unpack.mp tgt
  obtain rfl : p₀ = p := by
    refine entries_same src.edges frame.edges ?_
    intro i j n
    rw [Encodes.eq ed,sibling_iff s src sm (sm.original s n)]
    constructor
    · exact fun u => ⟨_,u,sm.original s (src.tree.inside _ _ n u)⟩
    rintro ⟨_,u,r⟩
    obtain rfl := sm.single _ r (sm.original s (src.tree.inside _ _ n u))
    exact u
  obtain rfl : f = w := by
    refine total_same src.full frame.full ?_
    intro i v n l
    obtain ⟨_,_,r⟩ := src.words.2 _ _ l
    refine (Exact.get wd).mpr ⟨n,_,_,_,sm.initial s n,l,unchanged_word r (sm.single _) ?_⟩
    intro a b x h
    have e : Link f b i x := ⟨_,l,_,_,h,(r.limits h).2.1,.inr rfl⟩
    exact sm.original s (src.tree.ord.1 _ n _ (src.prior _ _ _ e).2)
  obtain ⟨k,z⟩ := ex.2.1
  obtain ⟨_,j,l,q⟩ := (lab.at_tile s sm (sm.original s sm.first) src.data.single z).resolve_left
    (fun h => h.1 rfl)
  have keep (i v) (n : mem i d) (ne : i ≠ zero A) :
      lookup l₀ i v ↔ lookup t i v := by
    obtain ⟨_,_,h⟩ := src.mark n
    obtain ⟨_,r⟩ := (lab.at_tile s sm (sm.original s n) src.data.single h).resolve_right
      (fun a => ne a.1)
    exact ⟨fun a => (src.data.single h a) ▸ r,fun a => (frame.data.single r a) ▸ h⟩
  refine ⟨_,j,rfl,l,⟨_,q⟩,?_,keep⟩
  intro i v n
  by_cases h : i = zero A
  · subst i
    constructor
    · rintro ⟨_,r⟩
      obtain ⟨rfl,_⟩ := pair_split (src.data.single r z)
      exact ⟨_,q⟩
    rintro ⟨_,r⟩
    obtain ⟨rfl,_⟩ := pair_split (frame.data.single r q)
    exact ⟨_,z⟩
  exact exists_congr fun _ => keep i _ n h

#print axioms root_only

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
