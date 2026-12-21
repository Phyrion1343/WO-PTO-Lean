import OneYTruth.WeakTR.PortOverlap

/-! A restriction takes a finite image of the segment set. A surviving segment keeps its exact original letter and source namespace. -/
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

def Keep (d e z w : Obj A) :=
  ∃ a b x u v, z = triple a b x ∧ w = triple u v x ∧ Intersection a b d e u v

def Restrict (f d e g : Obj A) := ∀ w, mem w g ↔ ∃ z, mem z f ∧ Keep d e z w

omit [Nonempty N] [Nonempty R] in
theorem intersection_def (a : Shown B Γ p) (b : Shown B Γ q) (d : Shown B Γ l)
    (e : Shown B Γ α) (u : Shown B Γ β) (v : Shown B Γ γ) :
    Defined B Γ (fun z => Intersection (p z) (q z) (l z) (α z) (β z) (γ z)) :=
  ((le_def s a u).and ((le_def s d u).and
    (Defined.arithmetic s ((u.eq a).or (u.eq d))))).and
    (((le_def s v b).and ((le_def s v e).and
      (Defined.arithmetic s ((v.eq b).or (v.eq e))))).and (Defined.arithmetic s (u.mem v)))

theorem keep_def (o : Shown B Γ p) (l₀ : Shown B Γ q) (r : Shown B Γ l)
    (t : Shown B Γ α) : Defined B Γ (fun z => Keep (p z) (q z) (l z) (α z)) := by
  refine exObj s ?_
  intro Y Δ π m a h
  refine exObj s ?_
  intro Z Θ ρ n b y
  refine exObj s ?_
  intro T Ξ σ k x c
  refine exObj s ?_
  intro W Λ τ d u j
  refine exObj s ?_
  intro U Φ υ e v i
  let z := d.trans e
  let w := k.trans z
  let g := n.trans w
  let f := (m.trans g).ground B
  let a₀ := h.comp (g.ground B)
  let b₀ := y.comp (w.ground B)
  let x₀ := c.comp (z.ground B)
  let u₀ := j.comp (e.ground B)
  exact (Defined.arithmetic s ((r.comp f).eq (a₀.pair (b₀.pair x₀)))).and
    ((Defined.arithmetic s ((t.comp f).eq (u₀.pair (i.pair x₀)))).and
      (intersection_def s a₀ b₀ (o.comp f) (l₀.comp f) u₀ i))

theorem restrict_def (a : Shown B Γ p) (b : Shown B Γ q) (d : Shown B Γ l)
    (e : Shown B Γ α) : Defined B Γ (fun z => Restrict (p z) (q z) (l z) (α z)) := by
  refine allObj s ?_
  intro Y Δ π m w k
  refine (Defined.arithmetic s (k.mem (e.comp (m.ground B)))).iff (exObj s ?_)
  intro Z Θ ρ n z u
  let h := (m.trans n).ground B
  exact (Defined.arithmetic s (u.mem (a.comp h))).and
    (keep_def s (b.comp h) (d.comp h) u (k.comp (n.ground B)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Keep.single (o : IsOrd e) (p : Keep d e z x) (q : Keep d e z y) : x = y := by
  obtain ⟨_,_,_,_,_,rfl,rfl,h⟩ := p
  obtain ⟨_,_,_,_,_,u,rfl,t⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj u
  obtain ⟨rfl,rfl⟩ := h.single t o
  rfl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.spec (h : Restrict f d e g) :
    mem (triple u v x) g ↔ ∃ a b, mem (triple a b x) f ∧ Intersection a b d e u v := by
  rw [h]
  constructor
  · rintro ⟨_,p,a,b,_,_,_,rfl,k,w⟩
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj k
    exact ⟨_,_,p,w⟩
  rintro ⟨a,b,t,w⟩
  exact ⟨_,t,_,_,_,_,_,rfl,rfl,w⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.at_pos (h : Restrict f d e g) (p : Word a b f) (o : IsOrd e) :
    AtPos g i x ↔ Span d e i ∧ AtPos f i x := by
  constructor
  · rintro ⟨u,v,k,l⟩
    obtain ⟨z,y,w,r⟩ := h.spec.mp k
    exact ⟨r.new o l,_,_,w,r.old ((p.limits w).2.2.ord p.finish) l⟩
  rintro ⟨w,z,y,k,l⟩
  obtain ⟨u,v,m,n⟩ := overlap ((p.limits k).2.2.ord p.finish) o l w
  exact ⟨_,_,h.spec.mpr ⟨_,_,k,m⟩,n⟩

theorem restrict (p : Word a b f) (u : Le a d) (l : Le d e) (v : Le e b) :
    ∃ g, Word d e g ∧ Restrict f d e g := by
  have o := v.ord p.finish
  obtain ⟨g,k,w⟩ := SmallSet.finite_image s (J:=Keep d e)
    (fun h t => keep_def s (.const _ d) (.const _ e) h t)
    (fun _ _ _ => Keep.single o) p.finite
  have h : Restrict f d e g := w
  refine ⟨g,⟨o,l,k,?_,?_,?_⟩,h⟩
  · intro y a
    obtain ⟨_,_,_,_,_,_,_,_,rfl,t⟩ := (w _).mp a
    exact ⟨_,_,_,rfl,t.1.2.1,t.2.2,t.2.1.2.1⟩
  · intro i t
    obtain ⟨x,y⟩ := p.find (between p.finish u v t)
    obtain ⟨u,v,j⟩ := (h.at_pos p o).mpr ⟨t,y⟩
    exact ⟨_,_,_,j⟩
  intro i m n x m' n' y r r'
  obtain ⟨z,t,j,q⟩ := h.spec.mp r.1
  obtain ⟨z',t',j',q'⟩ := h.spec.mp r'.1
  obtain ⟨rfl,rfl,rfl⟩ := p.single _ _ _ _ _ _ _
    ⟨j,q.old ((p.limits j).2.2.ord p.finish) r.2⟩
    ⟨j',q'.old ((p.limits j').2.2.ord p.finish) r'.2⟩
  exact ⟨(q.single q' o).1,(q.single q' o).2,rfl⟩

#print axioms restrict
#print axioms Restrict.at_pos
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
