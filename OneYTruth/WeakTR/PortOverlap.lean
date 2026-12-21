import OneYTruth.WeakTR.PortJoin

/-! Left and right cuts of one segment. A consumed right tail is never recovered when an earlier formal prefix is used again. -/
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

def Hi (a d u : Obj A) := Le a u ∧ Le d u ∧ (u = a ∨ u = d)
def Lo (b e v : Obj A) := Le v b ∧ Le v e ∧ (v = b ∨ v = e)
def Intersection (a b d e u v : Obj A) := Hi a d u ∧ Lo b e v ∧ mem u v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Hi.least (h : Hi a d u) (p : Le a x) (q : Le d x) : Le u x :=
  h.2.2.elim (fun t => t.symm ▸ p) (fun t => t.symm ▸ q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Lo.greatest (h : Lo b e v) (p : Le x b) (q : Le x e) : Le x v :=
  h.2.2.elim (fun t => t.symm ▸ p) (fun t => t.symm ▸ q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Intersection.single (p : Intersection a b d e u v)
    (q : Intersection a b d e x y) (o : IsOrd e) : u = x ∧ v = y := by
  have t := q.2.1.2.1.ord o
  exact ⟨(p.1.least q.1.1 q.1.2.1).same (q.1.least p.1.1 p.1.2.1) (member_ord t q.2.2),
    (q.2.1.greatest p.2.1.1 p.2.1.2.1).same (p.2.1.greatest q.2.1.1 q.2.1.2.1) t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Intersection.old (p : Intersection a b d e u v) (o : IsOrd b)
    (t : Span u v i) : Span a b i := between o p.1.1 p.2.1.1 t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Intersection.new (p : Intersection a b d e u v) (o : IsOrd e)
    (t : Span u v i) : Span d e i := between o p.1.2.1 p.2.1.2.1 t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Intersection.both (p : Intersection a b d e u v)
    (m : Span a b i) (n : Span d e i) : Span u v i :=
  ⟨p.1.2.2.elim (fun t => t.symm ▸ m.1) (fun t => t.symm ▸ n.1),
    p.2.1.greatest m.2 n.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem overlap (o : IsOrd b) (w : IsOrd e) (m : Span a b i) (n : Span d e i) :
    ∃ u v, Intersection a b d e u v ∧ Span u v i := by
  obtain ⟨u,h⟩ : ∃ u, Hi a d u := by
    rcases SetTree.Build.compare _ _ (member_ord (m.2.ord o) m.1)
        (member_ord (n.2.ord w) n.1) with p|rfl|p
    · exact ⟨d,.inl p,.inr rfl,.inr rfl⟩
    · exact ⟨_,.inr rfl,.inr rfl,.inl rfl⟩
    exact ⟨a,.inr rfl,.inl p,.inl rfl⟩
  obtain ⟨v,l⟩ : ∃ v, Lo b e v := by
    rcases SetTree.Build.compare _ _ o w with p|rfl|p
    · exact ⟨b,.inr rfl,.inl p,.inl rfl⟩
    · exact ⟨_,.inr rfl,.inr rfl,.inl rfl⟩
    exact ⟨e,.inl p,.inr rfl,.inr rfl⟩
  have r := l.greatest m.2 n.2
  have q : mem u i := h.2.2.elim (fun t => t.symm ▸ m.1) (fun t => t.symm ▸ n.1)
  exact ⟨u,v,⟨h,l,r.down (l.1.ord o) q⟩,q,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Intersection.nested (p : Intersection a b d e u v)
    (q : Intersection u v i j x y) (h : Le d i) (l : Le j e) (o : IsOrd j)
    (w : IsOrd b) : Intersection a b i j x y := by
  have k := q.2.1.2.1.ord o
  have z := member_ord k q.2.2
  refine ⟨⟨p.1.1.chain q.1.1 z,q.1.2.1,?_⟩,
    ⟨q.2.1.1.chain p.2.1.1 w,q.2.1.2.1,?_⟩,q.2.2⟩
  · rcases q.1.2.2 with t|t
    · rcases p.1.2.2 with r|r
      · exact .inl (t.trans r)
      exact .inr (((t.trans r).symm ▸ h : Le x i).same q.1.2.1 (q.1.2.1.ord z))
    exact .inr t
  rcases q.2.1.2.2 with t|t
  · rcases p.2.1.2.2 with r|r
    · exact .inl (t.trans r)
    exact .inr (q.2.1.2.1.same ((t.trans r).symm ▸ l) o)
  exact .inr t

#print axioms overlap
#print axioms Intersection.nested
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
