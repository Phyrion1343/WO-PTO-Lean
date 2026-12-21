import OneYTruth.WeakTR.PortWakeMap

/-! §6.3. Tables after activation, including all old columns strictly before the issuer. -/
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

variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

theorem Woken.tables : Tables d' p₂ f' l₂ := by
  have tm := wk.cfg.template s wk.head
  have tot := Exact.total wk.words (carry_words s wk.src wk.last tm wk.add wk.full wk.le)
  have tab := wk.cfg.frame s
  refine ⟨finite_sum s wk.add ((omega_ord _).1 _ wk.src.size _ wk.last) tab.size,
    ?_,?_,tot,Exact.total wk.labels (carry_map s wk.src wk.last tm wk.add),
    fun _ _ _ m n => tot.single m n,?_⟩
  · intro z
    constructor
    · intro m
      obtain ⟨i,j,rfl,k⟩ := (wk.edges z).mp m
      exact ⟨_,_,rfl,(graft_ends wk.src wk.last wk.add _ _ k).1,SetTree.entry_iff.mpr m⟩
    rintro ⟨_,_,rfl,_,m⟩
    exact SetTree.entry_iff.mp m
  · rw [Encodes.eq wk.edges]
    exact graft_tree s wk.src wk.last tm wk.add
  intro i v l
  have n := tot.domain l
  refine ⟨n,?_⟩
  rcases (offset_suffix s wk.add).cover _ n with p|⟨k,p⟩
  · exact (wk.src.words.2 _ _ (((wk.keep s).word p).mp l)).2
  by_cases h : k = zero A
  · subst k
    obtain rfl := (offset_suffix s wk.add).single p wk.first
    exact ⟨_,(wk.kept s l).1⟩
  obtain ⟨_,r,_⟩ := wk.real_part s p h l
  exact ⟨_,r.1⟩

omit [Nonempty N] [Nonempty R] in
theorem Woken.old_part : Replica (Stay u) d p₀ f l₀ d' p₂ f' l₂ := by
  have a := wk.src.tree.ord
  have o := member_ord a wk.last
  have v := wk.keep s
  refine ⟨stay_low s u,fun _ _ _ p q => p.2.symm.trans q.2,?_,?_,?_,?_,?_,?_⟩
  · rintro i _ ⟨l,rfl⟩
    exact ⟨a.1 _ wk.last _ l,wk.add.start.down wk.add.ord l⟩
  · rintro i _ j ⟨l,rfl⟩ m
    exact ⟨_,⟨o.1 _ l _ m,rfl⟩,m⟩
  · rintro i _ j ⟨l,rfl⟩ m
    exact ⟨_,⟨o.1 _ l _ (wk.src.tree.back (a.1 _ wk.last _ l) m),rfl⟩,(v.parent l).mpr m⟩
  · rintro i _ k ⟨l,rfl⟩ ⟨_,m⟩
    exact ⟨_,(v.label l).mpr m⟩
  · rintro i _ k ⟨l,rfl⟩ ⟨_,m,r⟩
    exact ⟨_,(v.word l).mpr m,r⟩
  rintro i _ j w ⟨l,rfl⟩
  constructor
  · rintro ⟨_,m,r⟩
    have h : Link f j i w := ⟨_,(v.word l).mp m,r⟩
    exact ⟨_,h,o.1 _ l _ (wk.src.prior _ _ _ h).2,rfl⟩
  rintro ⟨_,⟨_,m,r⟩,_,rfl⟩
  exact ⟨_,(v.word l).mpr m,r⟩

omit [Nonempty N] [Nonempty R] in
theorem Woken.old_point (l : mem i u) : Point (lookup p₂) d' f' l₂ i := by
  have n := wk.src.tree.ord.1 _ wk.last _ l
  refine (wk.old_part s).point (i:=i) ⟨l,rfl⟩ (wk.src.points _ n) ?_
  rintro ⟨_,⟨_,m⟩,leaf,_⟩
  refine ⟨⟨_,((wk.keep s).label l).mpr m⟩,?_⟩
  intro j nj p
  rw [Encodes.eq wk.edges] at p
  rcases p with ⟨v,q⟩|⟨_,_,⟨_,q⟩|⟨_,_,q⟩⟩
  · exact leaf _ (wk.src.tree.ord.1 _ wk.last _ v) q
  · exact leaf _ wk.last q
  exact (offset_suffix s wk.add).lower q l

#print axioms Woken.tables
#print axioms Woken.old_point

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
