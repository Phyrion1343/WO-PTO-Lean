import OneYTruth.WeakTR.PortMirrorEnd

/-! Truncating a mirrored suffix preserves every earlier address. -/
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

variable (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
include sf last₀ pack src raw

omit [Nonempty N] [Nonempty R] in
theorem Mirrored.cut
    (a : Exact (lookup p₀) i p₂) (b : Exact (lookup f) i W₀)
    (c : Exact (lookup p₁) z p₃) (r : Exact (lookup f') z W₁)
    (h : ∀ j w t, Short D i j w → lookup l₂ j t → lookup l₃ w t) :
    Mirrored (Short D i) lib base v i p₂ W₀ l₂ z p₃ W₁ l₃ := by
  have q := sf.shorter s last₀ src.tree.ord raw.tree.ord
  have m := (sf.into last₀).1
  refine ⟨q.low,q.single,fun p => q.into p,q.total,fun r t => q.lt r t,?_,fun t u => h _ _ _ t u,fun _ _ t => pack.off t.2,?_⟩
  · rintro j w y ⟨x,t⟩
    have w₀ := (sf.lt t last₀).mp x
    have root : RootAt p₂ j ↔ RootAt p₀ j := by
      simp only [RootAt,← a.before j _ x]
    rw [← c.before _ _ w₀,pack.parent t,root]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨k,g,n⟩
      have v := (member_ord src.tree.ord m).1 _ x _ (src.tree.back (sf.into t).1 g)
      exact ⟨_,(a.before _ _ x).mp g,v,n⟩
    rintro ⟨_,g,_,n⟩
    exact ⟨_,(a.get.mp g).2,n⟩
  rintro j w x y ⟨l,t⟩ x₀ y₀
  have l₀ := (b.get.mp x₀).2
  obtain ⟨_,t₀,t₁,rel⟩ := pack.word t l₀ (r.get.mp y₀).2
  refine ⟨_,t₀,t₁,rel.changeMap t₀ ?_⟩
  rintro a v p ⟨_,o⟩
  exact ⟨(member_ord src.tree.ord m).1 _ l _ (src.prior _ _ _ ⟨_,l₀,o⟩).2,p⟩

omit src in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.limit (n : Le u e) : Le u z := by
  rcases SetTree.Build.compare _ _ (n.ord raw.tree.ord)
    (member_ord raw.tree.ord (pack.ends last₀).2) with t|t|t
  · exact .inl t
  · exact .inr t
  exact (sf.lower last₀ t).elim

omit src in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.replaced_delta (n : Le u z) (o : IsOrd z) (_b : mem v u)
    (x : Exact (lookup p₁) z p₃) (y : Exact (lookup f') z W₁)
    (t : DeltaLabels p₁ l₁ z m l₃) :
    Replaced u v p₁ f' l₁ p₃ W₁ l₃ := by
  refine ⟨fun _ _ a => x.before _ _ (n.down o a),
    fun _ a _ => y.before _ _ (n.down o a),?_,?_⟩
  · intro i q ne w
    have h := pack.outer sf last₀ q ne
    constructor
    · intro p
      obtain ⟨_,_,z'⟩ := raw.mark (raw.data.domain p)
      obtain rfl := raw.data.single p z'
      exact (Exact.get t).mpr ⟨n.down o q,_,_,z',.inr ⟨h,rfl⟩⟩
    intro p
    obtain ⟨_,_,j,⟨r,_⟩|⟨_,rfl⟩⟩ := (Exact.get t |>.mp p).2
    · exact (h r).elim
    exact j
  rintro k ⟨_,p⟩
  obtain ⟨_,_,j,⟨_,l⟩|⟨_,l⟩⟩ := (Exact.get t |>.mp p).2
  · exact (pair_split l).1.symm ▸ (show Kind l₁ v _ from ⟨_,j⟩)
  exact (pair_split l).1.symm ▸ (show Kind l₁ v _ from ⟨_,j⟩)

#print axioms Mirrored.cut
#print axioms Mirrored.replaced_delta
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
