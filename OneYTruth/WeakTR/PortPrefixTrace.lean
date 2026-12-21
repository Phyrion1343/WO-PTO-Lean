import OneYTruth.WeakTR.PortWrite

/-! Changing a final forest does not affect parent traces wholly in the retained prefix. -/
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


def SameBefore (u p q : Obj A) :=
  ∀ i j, mem i u → (lookup p i j ↔ lookup q i j)

theorem SameBefore.trace (a : SameBefore u p₀ p₁)
    (o : Preorder (lookup p₀) d) (l : Le u d) (n : mem i u)
    (h : Trace (lookup p₀) i j) : Trace (lookup p₁) i j := by
  have sub : Internal (lookup p₀) u := fun x y b v =>
    (l.ord o.ord).1 _ b _ (o.back (l.down o.ord b) v)
  exact h.induct s (S:=Trace (lookup p₁) i) sub n
    (fun z => trace_parent_def s (.const _ _) (.const _ _) z) (.refl _ _)
    (fun x y m v k => k.trans (.edge ((a x y m).mp v)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SameBefore.symm (a : SameBefore u p₀ p₁) : SameBefore u p₁ p₀ :=
  fun i j m => (a i j m).symm

theorem SameBefore.hidden (a : SameBefore u p₀ p₁)
    (o : Preorder (lookup p₀) d) (l : Le u d)
    (q : Preorder (lookup p₁) e) (b : Le u e) (n : mem w u) :
    Hidden D p₂ p₀ i w ↔ Hidden D p₂ p₁ i w := by
  have r (v) : Trace (lookup p₀) w v ↔ Trace (lookup p₁) w v :=
    ⟨a.trace s o l n,a.symm.trace s q b n⟩
  simp only [Hidden,r]

structure Tip (D : Class₂ A) (p e q i u : Obj A) : Prop where
  limit : Le u e
  prior : ∀ j z, D j z → mem z u
  range : ∀ z, mem z e → (Hidden D p q i z ↔ ¬mem z u)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tip.host (t : Tip D p₀ e p₁ i u) (c : D i v) : mem v u :=
  t.prior _ _ c

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tip.spine (t : Tip D p₀ e p₁ i u)
    (p : Spine D d p₀ e p₁) (k : Preorder (lookup p₂) e')
    (m : Le u e') (a : SameBefore u p₁ p₂) : Spine D d p₀ e' p₂ := by
  refine ⟨p.low,p.single,fun b => ⟨(p.ends b).1,m.down k.ord (t.prior _ _ b)⟩,
    p.all,fun b c => p.lt b c,fun b => ?_⟩
  exact (a _ _ (t.prior _ _ b)).symm.trans (p.parent b)

theorem Occupies.tip (p : Occupies D p₀ i v e p₁ f' l₁ y)
    (sp : Spine D d p₀ e p₁) (o : Preorder (lookup p₀) d)
    (q : Preorder (lookup p₁) e) (m : Register.Later w e)
    (k : Hidden D p₀ p₁ i w) :
    ∃ u, Tip D p₀ e p₁ i u ∧ ∃ b r f l, ∃ E : Class₂ A,
      y = Diagram b r f l ∧ Frame b r f l ∧
      Parcel E v b r f l e p₁ f' l₁ ∧ Suffix E u b e := by
  obtain ⟨b,r,f,l,h,rfl,frm,j,c,t⟩ := p
  obtain ⟨u,z⟩ := c.all _ j
  have n := (c.ends z).2
  have g := ((t _).mp ⟨_,z⟩).2
  have y₀ : ∀ j v, Image h (zero A) j v → ¬mem v u :=
    fun j v t n => SetTree.zero A _ ((c.lt t z).mpr n)
  have cover : ∀ v, mem v e → mem v u ∨ ∃ j, Image h (zero A) j v := by
    intro v l
    rcases SetTree.Build.compare _ _ (member_ord q.ord n) (member_ord q.ord l)
      with x|x|x
    · exact .inr ((t v).mpr ⟨l,sp.hidden_suffix s o q m k l (.inl x) n g⟩)
    · subst v
      exact .inr ⟨_,z⟩
    exact .inl x
  refine ⟨u,⟨.inl n,?_,?_⟩,_,_,_,_,_,rfl,frm,c,c.low,c.single,
    fun p => c.ends p,c.all,fun p => y₀ _ _ p,cover,fun a b => c.lt a b⟩
  · intro j v t₀
    rcases cover v (sp.ends t₀).2 with l|r
    · exact l
    exact (((t v).mp r).2.not_visible s sp o q t₀).elim
  intro v h
  constructor
  · intro p
    obtain ⟨_,r⟩ := (t v).mpr ⟨h,p⟩
    exact y₀ _ _ r
  exact fun b => ((t v).mp ((cover v h).resolve_left b)).2

#print axioms Occupies.tip

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
