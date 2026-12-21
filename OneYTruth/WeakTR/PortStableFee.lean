import OneYTruth.WeakTR.PortPaidInduction

/-! §5.2. A reset cannot change the label of a working G. All other direct G entries are unchanged. -/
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


variable (src : Frame d p₀ f l₀) (tgt : Frame e p₁ f' l₁)
    (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ u) (st : Staff k₀ d p₀ f l₀ reds)
    (red : mem x reds) (nap : Rest d p₀ f l₀ x k₀ z)
    (ni : mem i u) (after : mem z i) (par : lookup p₀ i x) (chip : Kind l₀ i (chipF A))
include src tgt rw₀ st red nap ni after par chip

theorem stable_g (own : Kind l₀ x (normal A)) (avoid : lookup p₀ u i → ¬Kind l₀ u (chipG A)) :
    DirectG d p₀ l₀ i = DirectG e p₁ l₁ i := by
  have early {j m} (r : mem j u) : DirectG d p₀ l₀ i j m ↔ DirectG e p₁ l₁ i j m := by
    have a := src.tree.ord.1 _ rw₀.cut _ r
    have b := (rw₀.limit s).down tgt.tree.ord r
    have h := rw₀.prefix s src (j:=i) r
    have keep (ed : lookup p₀ j i) (g₀ : Kind l₀ j (chipG A)) : ¬lookup p₀ u j :=
      st.leaf src red nap (show WorkingG d p₀ l₀ x z j from
        ⟨a,(member_ord src.tree.ord a).1 _ (src.tree.back a ed) _ after,g₀,
          _,ed,chip,par,own⟩) _ rw₀.cut
    constructor
    · rintro ⟨_,ed,l⟩
      exact ⟨b,h.mp ed,(same_label_before s src tgt rw₀ r (keep ed ⟨_,l⟩)).mp l⟩
    rintro ⟨_,ed,l⟩
    have ed₀ := h.mpr ed
    by_cases v : lookup p₀ u j
    · have kind : Kind l₀ j (chipG A) := by
        rcases rw₀ with ⟨_,_,rfl,_,_,t⟩|⟨_,_,_,_,_,_,_,sm,_,data⟩
        · exact (t.kind r).mpr ⟨_,l⟩
        obtain ⟨_,_,k⟩ := src.mark a
        have q := ((data.at_tile s sm (sm.original s a) src.data.single k).resolve_right
          (fun q => SetTree.irrefl _ (q.1 ▸ r))).2
        rw [← (pair_split (tgt.data.single q l)).1]
        exact ⟨_,k⟩
      exact (keep ed₀ kind v).elim
    exact ⟨a,ed₀,(same_label_before s src tgt rw₀ r v).mpr l⟩
  funext j m
  apply propext
  by_cases a : mem j u
  · exact early a
  apply iff_of_false
  · rintro ⟨q,v,h⟩
    rcases SetTree.Build.compare _ _ (member_ord src.tree.ord q)
      (member_ord src.tree.ord rw₀.cut) with l|rfl|l
    · exact a l
    · exact avoid v ⟨_,h⟩
    rcases rw₀ with ⟨t,_⟩|⟨_,_,_,_,_,ex,_⟩
    · exact opposite (member_ord src.tree.ord t.1) (t.2 _ q) l
    obtain ⟨_,p,m⟩ := ex.child s src q l
    obtain rfl := src.tree.single v p
    exact opposite (member_ord src.tree.ord (src.tree.inside _ _ q v)) m ni
  rintro ⟨q,v,h⟩
  have r : Le u j := by
    rcases SetTree.Build.compare _ _ ((rw₀.limit s).ord tgt.tree.ord)
      (member_ord tgt.tree.ord q) with h|h|h
    · exact .inl h
    · exact .inr h
    exact (a h).elim
  obtain ⟨ed,_,_,_,_,_,_,_,sm,_,lab,t⟩ := rw₀.later s src ni q r v
  obtain ⟨_,_,l⟩ := src.mark rw₀.cut
  obtain ⟨_,_,_,lt⟩ := (lab.at_tile s sm t src.data.single l).resolve_left (fun p => p.1 rfl)
  apply avoid ed
  rw [← (pair_split (tgt.data.single lt h)).1]
  exact ⟨_,l⟩

#print axioms stable_g

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
