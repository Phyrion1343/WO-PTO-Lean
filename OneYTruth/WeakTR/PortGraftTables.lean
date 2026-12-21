import OneYTruth.WeakTR.PortGraftTree

/-! Columns before an issue are preserved, and each installed word has its template length. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
    (tm₀ : Template a d' p₁ f' l₁) (add₀ : SumScale u d' g e)
include frm last₀ tm₀ add₀
variable (ed : GraftEdges p₀ p₁ u g p₂) (lab : GraftData l₀ l₁ u g e l₂)
    (wd : GraftWords f f' u g a h e W₀)
include ed lab wd

theorem graft_tables (q : Word (zero A) b h) (m : Le a b) : Tables e p₂ W₀ l₂ := by
  have y := tm₀.2.2.1
  have size := finite_sum s add₀ ((omega_ord _).1 _ frm.size _ last₀) y.size
  have total := Exact.total wd (carry_words s frm last₀ tm₀ add₀ q m)
  refine ⟨size,?_,?_,total,Exact.total lab (carry_map s frm last₀ tm₀ add₀),
    fun _ _ _ a b => total.single a b,?_⟩
  · apply Exact.entries (K:=Graft p₀ p₁ u g)
    intro z
    rw [show mem z p₂ ↔ _ from ed z]
    constructor
    · rintro ⟨i,v,rfl,t⟩
      exact ⟨_,_,rfl,(graft_ends frm last₀ add₀ _ _ t).1,t⟩
    rintro ⟨_,_,rfl,_,t⟩
    exact ⟨_,_,rfl,t⟩
  · rw [Encodes.eq ed]
    exact graft_tree s frm last₀ tm₀ add₀
  intro i z p
  refine ⟨total.domain p,?_⟩
  rcases ((Exact.get wd).mp p).2 with ⟨_,r⟩|⟨j,w,_,r,t⟩
  · exact (frm.words.2 _ _ r).2
  obtain ⟨_,_,v⟩ := y.words.2 _ _ r
  obtain ⟨_,k,l⟩ := bind_word s (offset_low s g) (offset_suffix s add₀).single
    (tm₀.2.2.2 _ _ r).1 v (graft_defined tm₀ add₀ r) q m
  obtain rfl := t.unique s v l
  exact ⟨_,k⟩

#print axioms graft_tables

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
