import OneYTruth.WeakTR.DiagramReply
import OneYTruth.WeakTR.GridParameters

/-! Use finite grids to pack exactly the frozen left part and affordable endpoint requests. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

def MapDef (F : Obj A → Obj A) := WRel (fun x y => F x = y)

theorem use_map (v : MapDef F) (k : Shown B Γ p) {Q : X → Obj A → Prop}
    (h : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ x : Y → Obj A, Shown B Δ x → Defined B Δ (fun j => Q (π j) (x j))) :
    Defined B Γ (fun j => Q j (F (p j))) := by
  have d : Defined B Γ (fun j => ∃ x, F (p j) = x ∧ Q j x) := by
    refine exObj s ?_
    intro Y Δ π m x r
    exact (v (k.comp (m.ground B)) r).and (h π m x r)
  exact d.congr fun _ => ⟨fun ⟨_,l,r⟩ => l.symm ▸ r,fun t => ⟨_,rfl,t⟩⟩

theorem pins (u : Grid d) (h : Available c d) (v : MapDef F) :
    ∃ f, Param c f ∧ ∀ x y, read f x y ↔ mem x d ∧ mem (F x) c ∧ F x = y := by
  let L x y := ∃ a, F x = a ∧ mem a c ∧ pair x a = y
  have l : WRel L := by
    intro X Γ x y p q
    refine exObj s ?_
    intro Y Δ π m a b
    let t := p.comp (m.ground B)
    exact (v t b).and ((Defined.arithmetic s (b.mem (.const _ _))).and
      (Defined.arithmetic s ((t.pair b).eq (q.comp (m.ground B)))))
  have p : ∀ x, mem x d → ∀ y, L x y → Param c y := by
    rintro x k y ⟨a,_,g,rfl⟩
    exact (h _ k).pairing (.of_mem g)
  have j : ∀ x, mem x d → ∀ a b, L x a → L x b → a = b := by
    rintro x _ a b ⟨_,rfl,_,rfl⟩ ⟨_,rfl,_,rfl⟩
    rfl
  obtain ⟨f,k,t⟩ := u.pack (J:=L) l p j
  refine ⟨f,k,fun x y => SetTree.entry_iff.trans ((t _).trans ?_)⟩
  constructor
  · rintro ⟨z,l,a,rfl,g,e⟩
    obtain ⟨rfl,rfl⟩ := pair_split e
    exact ⟨l,g,rfl⟩
  rintro ⟨l,g,rfl⟩
  exact ⟨x,l,_,rfl,g,rfl⟩

theorem terminals (u : Grid d) (h : Available c d)
    (v : MapDef F) (k : WRel J) (o : IsOrd c) (l : mem i c ∨ i = c) :
    ∃ t, Param c t ∧ ∀ a x, read t a x ↔ ∃ j, mem j d ∧ mem x d ∧
      F j = a ∧ mem a i ∧ J a (F x) := by
  obtain ⟨r,z⟩ := cross s d d
  let L b y := ∃ j x a g, pair j x = b ∧ F j = a ∧ F x = g ∧ mem a i ∧ J a g ∧ pair a x = y
  have w : WRel L := by
    intro X Γ b y p q
    refine exObj s ?_
    intro Y Δ π m j u
    refine exObj s ?_
    intro Z Θ ρ n x e
    refine exObj s ?_
    intro T Ξ σ t a r
    refine exObj s ?_
    intro D Ψ τ f g b
    let c := t.trans f
    let d := n.trans c
    let o := (m.trans d).ground B
    let s₁ := u.comp (d.ground B)
    let s₂ := e.comp (c.ground B)
    let s₃ := r.comp (f.ground B)
    exact (Defined.arithmetic s ((s₁.pair s₂).eq (p.comp o))).and ((v s₁ s₃).and
      ((v s₂ b).and ((Defined.arithmetic s (s₃.mem (.const _ _))).and
        ((k s₃ b).and (Defined.arithmetic s ((s₃.pair s₂).eq (q.comp o)))))))
  have p : ∀ y, mem y r → ∀ b, L y b → Param c b := by
    rintro _ u _ ⟨j,x,a,_,rfl,_,_,g,_,rfl⟩
    have m : mem a c := l.elim (fun t => o.1 _ t _ g) (fun t => t ▸ g)
    exact (Param.of_mem m).pairing (h _ (z.paired.mp u).2)
  have j : ∀ x, mem x r → ∀ a b, L x a → L x b → a = b := by
    rintro _ _ _ _ ⟨_,_,_,_,rfl,rfl,rfl,_,_,rfl⟩ ⟨_,_,_,_,e,rfl,rfl,_,_,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_split e
    rfl
  obtain ⟨f,m,t⟩ := (u.cross s u z).pack (J:=L) w p j
  refine ⟨f,m,fun a x => SetTree.entry_iff.trans ((t _).trans ?_)⟩
  constructor
  · rintro ⟨_,b,j,y,u,g,rfl,rfl,rfl,l,h,e⟩
    obtain ⟨rfl,rfl⟩ := pair_split e
    exact ⟨j,(z.paired.mp b).1,(z.paired.mp b).2,rfl,l,h⟩
  rintro ⟨j,m,b,rfl,n,q⟩
  exact ⟨_,z.paired.mpr ⟨m,b⟩,j,x,_,_,rfl,rfl,rfl,n,q,rfl⟩

#print axioms terminals
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
