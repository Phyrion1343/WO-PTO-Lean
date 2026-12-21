import OneYTruth.WeakTR.PortRightPreserve

/-! Restrict the matching relation to an old prefix. Marks may change while kinds stay fixed. -/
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

def Trim (D : Class₂ A) (u i j : Obj A) := mem i u ∧ D i j

omit [Nonempty N] [Nonempty R] in
theorem trim_low (l : WRel D) (u : Obj A) : WRel (Trim D u) :=
  fun p q => (Defined.arithmetic s (p.mem (.const _ _))).and (l p q)

variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

omit s [Nonempty R] [Nonempty O] in
theorem Matches.trim (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u')
    (tgt : Frame u p₁ W₀ l₁) (ed : Exact (lookup p₀) u p₁)
    (wd : Exact (lookup f) u W₀)
    (labs : ∀ i t, mem i u → Kind l₀ i t → Kind l₁ i t) :
    Matches ht₀ M ι₁ (Trim D u) u p₁ W₀ l₁ := by
  have n := (mt₀.ends p).1
  have o := member_ord mt₀.frm.tree.ord n
  have prev {i x} (h : Trim D u i x) := (mt₀.order h.2 p).mp h.1
  refine ⟨tgt,fun _ _ _ h l => mt₀.single h.2 l.2,
    fun h => ⟨h.1,(mt₀.ends h.2).2.1,fr.kept (prev h)⟩,?_,
    fun h l => mt₀.order h.2 l.2,?_,?_⟩
  · intro i h
    obtain ⟨_,q⟩ := mt₀.all _ (mt₀.frm.tree.ord.1 _ n _ h)
    exact ⟨_,h,q⟩
  · intro i x y h
    rw [← fr.leg (prev h),mt₀.bottom h.2]
    have same (j) : lookup p₁ i j ↔ lookup p₀ i j :=
      ed.get.trans (and_iff_right h.1)
    constructor
    · rintro (⟨q,rfl⟩|⟨j,q,d⟩)
      · exact .inl ⟨fun j l => q j ((same _).mp l),rfl⟩
      exact .inr ⟨_,(same _).mpr q,o.1 _ h.1 _ (mt₀.frm.tree.back (mt₀.ends h.2).1 q),d⟩
    rintro (⟨q,rfl⟩|⟨j,q,_,d⟩)
    · exact .inl ⟨fun j l => q j ((same _).mpr l),rfl⟩
    exact .inr ⟨_,(same _).mp q,d⟩
  intro i x h
  obtain ⟨_,_,_,_,z,b,l,t,a,q⟩ := mt₀.rows h.2
  have lab := fun k => labs i k h.1
  refine ⟨_,_,_,_,wd.get.mpr ⟨h.1,z⟩,b,l,fr.stats (prev h) t,?_,?_⟩
  · exact a.imp (fun p => ⟨p.1.imp (lab _) (lab _),p.2⟩)
      (fun p => ⟨Or.imp (lab _) (lab _) p.1,p.2⟩)
  intro r y v
  rcases q _ _ v with ⟨a,b,c,d⟩|⟨j,w,rfl,n,d⟩
  · exact .inl ⟨a,b,c,(fr.leg (prev h)).mp d⟩
  exact .inr ⟨_,_,rfl,⟨o.1 _ h.1 _ (mt₀.frm.prior _ _ _ ⟨_,z,v⟩).2,n⟩,(fr.leg (prev h)).mp d⟩
#print axioms Matches.trim

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
