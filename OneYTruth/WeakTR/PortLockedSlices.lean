import OneYTruth.WeakTR.PortOldSegment

/-! A renewed root payment and a retained star query use only the current physical slice. -/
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
theorem OldSegment.root (o : IsOrd b) (seg : OldSegment b w r m k)
    (tab : Archive b good lib t) (p : Part f j m k (privateName t r))
    (q : Address w j (zero A)) (a₀ : lookup W₀ u w) (c : HasWords W₀ d)
    (z₀ : mem z good)
    (new : Issued K D W₀ u (zero A) j W₁ y r' W₂ z) :
    Le m r' ∧ Read f j m (installed t (replyA r' z)) ∧ WordAt b m r' b := by
  obtain ⟨_,_,_,_,_,_,cut,_⟩ := new
  obtain ⟨_,_,h,live⟩ := seg
  have le := live.no_cross (h.ord o) p.2 cut c a₀
  have jb := p.2.2.chain h o
  have jo := jb.ord o
  have v : WordAt b m j j := ⟨o,live.1,.inl p.2.1,.inr rfl,jb⟩
  obtain ⟨_,l,m',_⟩ := cut.successor jo
  refine ⟨le,⟨_,_,_,j,_,p,.inr (.inr ⟨live.name p.2 q,rfl⟩),
    (tab.exact _ _).mpr (query_iff.mpr ⟨v,p.2.1,
      .inr ⟨rfl,_,_,_,le,l,m',z₀,rfl⟩⟩),rfl⟩,
    o,live.1,le,.inl (jb.down o cut.1),.inr rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OldSegment.star (o : IsOrd b) (seg : OldSegment b w r m k)
    (fr : Frozen K J b scene top good lib) (tab : Archive b good lib t)
    (p : Part f j m k (privateName t r)) (q : AtPos w j (star A))
    (external : External J w j i y) (res : mem y scene) :
    ∃ v, Read f j m (installed t (replyB v i y)) ∧
      WordAt i m v i ∧ Clip r m i v ∧ Le i k := by
  obtain ⟨r₀,_,h,live⟩ := seg
  have jb := p.2.2.chain h o
  have jo := jb.ord o
  have mi := live.external external
  have ij := external.2.2.1
  have ib := jb.down o ij
  have io := member_ord jo ij
  have rj := live.dummy p.2 q
  obtain ⟨v,clip,mv,vi⟩ := clip_exists r₀ io mi
  obtain ⟨a,q₀,ma,aj⟩ := clip_exists r₀ jo (.inl p.2.1)
  have lt : mem a j := by
    rcases aj with l|rfl
    · exact l
    exact (opposite r₀ ((q₀.exact r₀ ⟨p.2.1,.inr rfl⟩).mp (.inr rfl)) rj).elim
  have before : Clip a m i v := by
    rcases q₀ with ⟨l,eq⟩|⟨_,_,eq⟩|⟨l,eq⟩ <;> subst a
    · have eq : v = m := by
        rcases clip with ⟨_,e⟩|⟨u,_,eq⟩|⟨u,eq⟩
        · exact e
        · exact eq.trans (l.same u (mi.ord io))
        exact eq.trans ((u.chain l (mi.ord io)).same mi (mi.ord io))
      exact .inl ⟨.inr rfl,eq⟩
    · exact clip
    exact (opposite r₀ l rj).elim
  have lib₀ := (fr.entries _ _).mpr ⟨⟨external.2.1,.inl ib⟩,res,external.2.2.2.2⟩
  exact ⟨_,⟨_,_,_,a,_,p,q₀,(tab.exact _ _).mpr
    (query_iff.mpr ⟨⟨o,live.1,ma,.inl lt,jb⟩,p.2.1,
      .inl ⟨lt,_,_,_,mi,ij,before,lib₀,rfl⟩⟩),rfl⟩,
    ⟨io,live.1,mv,vi,.inr rfl⟩,clip,.inl (p.2.2.down (h.ord o) ij)⟩

#print axioms OldSegment.star
#print axioms OldSegment.root

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
