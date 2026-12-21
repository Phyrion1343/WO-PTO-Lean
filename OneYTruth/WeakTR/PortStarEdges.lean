import OneYTruth.WeakTR.PortStarBase

/-! The left boundary of every surviving star piece after a seam or application. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarBase.copy (p : StarBase w) (v : Word (zero A) d w) (a : OnLetters K w)
    (q : Transport Eq K w z) : StarBase z :=
  p.move v a q (fun _ _ _ a b => a.symm.trans b) (fun _ _ _ _ _ => ⟨rfl,rfl⟩)
    (fun _ _ _ _ _ => rfl)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarBase.cover (p : StarBase w) (v : Word (zero A) d w)
    (m : mem (triple a b (star A)) w) (c : Hi a r u) (le : mem u e) (top₀ : Le e b)
    (prior : mem (zero A) r → ∃ y, Address z r y)
    (keep : ∀ j, Span r e j → ∀ y, AtPos w j y → AtPos z j y) :
    u = tag₁ A ∨ ∃ x, Address z u x := by
  have o := top₀.ord ((v.limits m).2.2.ord v.finish)
  rcases c.2.1 with t|t
  · have h := c.2.2.resolve_right (fun x => SetTree.irrefl _ (x ▸ t))
    subst a
    exact (p _ _ m).imp id (fun ⟨_,q⟩ => ⟨_,keep _ ⟨t,.inl le⟩ _ q⟩)
  subst r
  exact .inr (prior (c.1.down (member_ord o le) (p.left v m)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarBase.splice (p : StarBase g) (v : Word (zero A) a f)
    (w : Word (zero A) b g) (h : Splice f g c b z) (n : Le c a)
    (real : ∀ i, InPort i c → ∃ y, Address f i y) : StarBase z := by
  intro u e x
  obtain ⟨l,r,α,β,j⟩ := h
  rcases (j _).mp x with q|q
  · obtain ⟨_,_,k,m⟩ := α.spec.mp q
    have i := m.both (i:=e) (m.old ((v.limits k).2.2.ord v.finish) ⟨m.2.2,.inr rfl⟩)
      (m.new (n.ord v.finish) ⟨m.2.2,.inr rfl⟩)
    obtain ⟨_,y⟩ := real _ (m.new (n.ord v.finish) i)
    exact (Outside.ne (.inr (.inl rfl)) _ (v.unique
      ⟨_,_,k,m.old ((v.limits k).2.2.ord v.finish) i⟩ y)).elim
  obtain ⟨_,_,k,m⟩ := β.spec.mp q
  refine p.cover w k m.1 m.2.2 m.2.1.1 ?_ ?_
  · intro l
    obtain ⟨_,h⟩ := real _ ⟨l,.inr rfl⟩
    exact ⟨_,j.read.mpr (.inl ((α.at_pos v (n.ord v.finish)).mpr ⟨⟨l,.inr rfl⟩,h⟩))⟩
  exact fun _ i _ y => j.read.mpr (.inr ((β.at_pos w w.finish).mpr
    ⟨between w.finish (.inr rfl) m.2.1.2.1 i,y⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bind.based (p : StarBase h) (v : Word (zero A) d h) (n : Le e d)
    (q : Bind D e w h z) (on₀ : OnLetters D w) : StarBase z := by
  intro u k m
  have no : ∀ y, star A ≠ Addr y := Outside.ne (.inr (.inl rfl))
  rcases q with ⟨plain,r⟩|⟨a,f,g,f',w₀,t,_,_,r,x,y⟩
  · obtain ⟨_,_,_,l,rfl,rfl,c⟩ := r.spec.mp m
    rcases c with ⟨_,_,_,z,_⟩|⟨_,z⟩
    · exact (no _ z).elim
    cases z
    obtain ⟨_,_,_,_,b,⟨_,g,h⟩,j⟩ := plain
    rcases (j _).mp l with t|t
    · obtain ⟨_,q⟩ := b.2 _ _ ⟨_,_,t,(b.1.limits t).2.1,.inr rfl⟩
      exact (no _ q).elim
    obtain ⟨_,_,q⟩ := h _ _ ⟨_,_,t,(g.limits t).2.1,.inr rfl⟩
    exact (private_outer _ _ _ q.symm).elim
  rcases (y _).mp m with m|m
  · rcases (x _).mp m with m|m
    · obtain ⟨_,_,_,l,rfl,rfl,c⟩ := t.spec.mp m
      have b := w₀.2.1
      obtain ⟨_,rfl⟩ := b.2 _ _ ⟨_,_,l,(b.1.limits l).2.1,.inr rfl⟩
      obtain ⟨_,_,eq⟩ := c.real
      exact (no _ eq).elim
    obtain ⟨_,_,l,o⟩ := r.spec.mp m
    refine p.cover v l o.1 o.2.2 o.2.1.1 ?_ ?_
    · intro n
      obtain ⟨_,_,_,z⟩ := w₀.2.1.1.reads _ ⟨n,.inr rfl⟩
      obtain ⟨_,rfl⟩ := w₀.2.1.2 _ _ ⟨_,_,z⟩
      obtain ⟨_,b⟩ := w₀.internal on₀ _ _ _ z.1
      exact ⟨_,y.read.mpr (.inl (x.read.mpr (.inl (Transport.send t b ⟨_,_,z⟩))))⟩
    exact fun _ i _ a => y.read.mpr (.inl (x.read.mpr (.inr
      ((r.at_pos v (n.ord v.finish)).mpr ⟨between (n.ord v.finish) (.inr rfl) o.2.1.2.1 i,a⟩))))
  obtain ⟨_,a,b⟩ := w₀.2.2.1
  obtain ⟨_,_,eq⟩ := b _ _ ⟨_,_,m,(a.limits m).2.1,.inr rfl⟩
  exact (private_outer _ _ _ eq.symm).elim

#print axioms StarBase.splice
#print axioms Bind.based

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
