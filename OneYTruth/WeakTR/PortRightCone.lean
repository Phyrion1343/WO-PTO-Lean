import OneYTruth.WeakTR.PortRightEdges

/-! Full cones in the actual diagram are closed along every higher real leg. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

omit mt₀ in
theorem trace_to_top (frm : Frame d p₀ f l₀) (n : mem i d)
    (p : Trace (Link f c) i y) (q : Trace (Link f c) i x) (h : HeightAt f x c) :
    Trace (Link f c) y x := by
  refine p.induct s (S:=fun j => Trace (Link f c) j x) (frm.inside c) n
    (fun j => trace_link_def s (.const _ _) (.const _ _) j (.const _ _)) q ?_
  intro z w m e t
  exact t.tail s (frm.inside c) m (link_low s _ _) (frm.words.single c) e
    (by rintro rfl; exact halt_top frm h _ e)

omit mt₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem lower_path (frm : Frame d p₀ f l₀) (pos : mem (zero A) c)
    (le : Le c j) (e : Link f j i y) : Trace (Link f c) i y := by
  rcases le with l|rfl
  · exact frm.chains _ _ _ e _ pos l
  exact .edge e

omit s [Nonempty R] [Nonempty O] in
theorem Matches.higher (n : mem i d) (a : lookup f i w) (h : AtPos w j z)
    (l : mem (tag₁ A) j) : ∃ y, z = Addr y := by
  obtain ⟨_,p⟩ := mt₀.all _ n
  obtain ⟨_,_,_,_,u,_,_,_,_,v⟩ := mt₀.rows p
  obtain rfl := mt₀.frm.full.single a u
  rcases v _ _ h with ⟨_,_,rfl,_⟩|⟨y,_,q,_⟩
  · exact (SetTree.irrefl _ l).elim
  exact ⟨_,q⟩

theorem Matches.closed_cone (h : HeightAt f x c) (big : mem (tag₁ A) c) :
    HeatOK f l₀ c x := by
  have src := mt₀.frm
  have pos := h.1.1 _ big _ (z_one A)
  constructor
  · intro i u
    refine ⟨mt₀.ordinary u.1,?_⟩
    intro _ w j z a t l
    have n := src.full.domain a
    obtain ⟨_,_,wd⟩ := src.words.2 _ _ a
    obtain ⟨a',b',k⟩ := t
    have oj := Le.ord (wd.span k).2 wd.finish
    obtain ⟨y,rfl⟩ := mt₀.higher n a ⟨_,_,k⟩ (Le.down l oj big)
    have e : Link f j i y := ⟨_,a,_,_,k⟩
    exact ⟨_,rfl,src.targets.target e,trace_to_top s src n (lower_path src pos l e) u.2 h⟩
  intro i j y o l e q
  exact ⟨o,(lower_path src pos l e).trans q.2⟩

#print axioms Matches.closed_cone

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
