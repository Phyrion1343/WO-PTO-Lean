import OneYTruth.WeakTR.PortEmbedding

/-! Natural-number representatives order the possible states of a fixed scene. They can also distinguish histories of different forests. -/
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

def NameBy (h : SetTree.Diagram A) (i x : Obj A) :=
  ∃ n, i = num A n ∧ node h n = x ∧ ∀ m, B.test lessIndex m n → node h m ≠ x

theorem name_low (h : SetTree.Diagram A) : WRel (NameBy h) := by
  intro X Γ i x l r
  refine Defined.exN ?_
  intro Y Δ π f n v
  refine (Defined.arithmetic s ((l.comp (f.ground B)).eq (Expr.num A v))).and
    ((Defined.arithmetic s ((SetTree.node_def _ h _ v).expr.eq (r.comp (f.ground B)))).and
      (Defined.allN ?_))
  intro Z Θ ρ m k w
  exact (Defined.test _ w (m.num v)).imp
    (Defined.arithmetic s ((SetTree.node_def _ h _ w).expr.eq
      (r.comp ((f.trans m).ground B)))).neg

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem NameBy.ord {h : SetTree.Diagram A} (p : NameBy h i x) : IsOrd i := by
  obtain ⟨n,rfl,_⟩ := p
  exact member_ord (omega_ord _) (full _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem NameBy.single {h : SetTree.Diagram A} (p : NameBy h i x)
    (q : NameBy h j x) : i = j := by
  obtain ⟨n,rfl,a,l⟩ := p
  obtain ⟨m,rfl,b,r⟩ := q
  exact congrArg (num A) (A.linear.trichotomous n m (fun u => r _ u a) (fun u => l _ u b))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem NameBy.inj {h : SetTree.Diagram A} (p : NameBy h i x)
    (q : NameBy h i y) : x = y := by
  obtain ⟨n,rfl,rfl,_⟩ := p
  obtain ⟨m,e,rfl,_⟩ := q
  exact congrArg (node h) (SetTree.injective A e)

theorem alphabet (d : Obj A) : ∃ J, Ordered d J := by
  obtain ⟨⟨h,k⟩,rfl⟩ := SetTree.points d
  let d := node h k
  have n (x) (l : mem x d) : ∃ i, NameBy h i x := by
    obtain ⟨i,_,rfl⟩ := SetTree.mem_node.mp l
    have t : Defined B (one N R O) (fun j => node h j = node h i) :=
      Defined.arithmetic s ((SetTree.node_def (ground B (one N R O)) h id (.inl rfl)).expr.eq (.const _ _))
    obtain ⟨j,w,r⟩ := Readback.minima A.model A.nat_induct _ (t.close s) ⟨i,rfl⟩
    exact ⟨_,j,rfl,w,r⟩
  let J (x y : Obj A) := ∃ i j, NameBy h i x ∧ NameBy h j y ∧ mem i j
  have o (x y i j) (p : NameBy h i x) (q : NameBy h j y) : J x y ↔ mem i j := by
    refine ⟨?_,fun w => ⟨_,_,p,q,w⟩⟩
    rintro ⟨i',j',a,b,u⟩
    rwa [p.single a,q.single b]
  refine ⟨J,?_,?_,?_,?_,?_⟩
  · intro X Γ x y a b
    refine exObj s ?_
    intro Y Δ π m i l
    refine exObj s ?_
    intro Z Θ ρ g j r
    let v := (m.trans g).ground B
    let l' := l.comp (g.ground B)
    exact (name_low s h l' (a.comp v)).and ((name_low s h r (b.comp v)).and
      (Defined.arithmetic s (l'.mem r)))
  · intro x l
    obtain ⟨i,p⟩ := n x l
    exact fun e => SetTree.irrefl _ ((o _ _ _ _ p p).mp e)
  · intro x y u v
    obtain ⟨i,p⟩ := n x u
    obtain ⟨j,q⟩ := n y v
    rw [o _ _ _ _ p q,o _ _ _ _ q p]
    rcases SetTree.Build.compare _ _ p.ord q.ord with l|rfl|l
    · exact .inl l
    · exact .inr (.inl (p.inj q))
    exact .inr (.inr l)
  · rintro x y z _ _ _ ⟨i,j,p,q,a⟩ ⟨j',t,q',r,b⟩
    rw [← q.single q'] at b
    exact ⟨_,_,p,r,r.ord.1 _ b _ a⟩
  rintro a f ⟨x,u⟩
  obtain ⟨i,l⟩ := n x (f _ u)
  let P (j : Obj A) := ∃ y, mem y a ∧ NameBy h j y
  have r : Wide P := by
    intro X Γ j c
    refine exObj s ?_
    intro Y Δ π m y t
    exact (Defined.arithmetic s (t.mem (.const _ a))).and
      (name_low s h (c.comp (m.ground B)) t)
  obtain ⟨j,_,⟨y,b,v⟩,g⟩ := Wide.minimal s (P:=P) r ⟨i,l.ord,_,u,l⟩
  refine ⟨_,b,?_⟩
  rintro z k ⟨m,p,t,w,u⟩
  exact g m (w.single v ▸ u) ⟨z,k,t⟩

#print axioms alphabet
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
