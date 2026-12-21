import OneYTruth.WeakTR.PortLayout

/-! The address maps ι_s in (2), with the common prefix fixed pointwise. -/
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

def ShiftTo (g x k i v : Obj A) :=
  (mem i x ∧ i = v) ∨ (Le x i ∧ lookup g (pair k i) v)

def Rename (g x z v : Obj A) := ∃ k i, z = pair k i ∧ ShiftTo g x k i v

omit [Nonempty N] [Nonempty R] in
theorem shift_def (g₀ : Shown B Γ p) (x₀ : Shown B Γ q) (k₀ : Shown B Γ l) (i₀ : Shown B Γ α) (v₀ : Shown B Γ β) :
    Defined B Γ (fun τ => ShiftTo (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (i₀.mem x₀))
      (Defined.arithmetic s (i₀.eq v₀)))
    (Defined.and (le_def s x₀ i₀)
      (Defined.arithmetic s (g₀.entry (k₀.pair i₀) v₀))))

theorem rename_def (g₀ : Shown B Γ p) (x₀ : Shown B Γ q) (z₀ : Shown B Γ l) (v₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Rename (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))
      (shift_def s (g₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (v₀.comp ((m1.trans m2).ground B)))))


structure AddressMap (x u a d g e h : Obj A) extends Layout x u a d g e where
  eq : ∀ k i v, Image h k i v ↔ Le k a ∧ mem i u ∧ ShiftTo g x k i v

theorem Layout.addresses (c : Layout x u a d g e) :
    ∃ h, AddressMap x u a d g e h := by
  obtain ⟨a',o,l⟩ := ordinal_next c.count
  obtain ⟨b,r⟩ := rows s a' u
  have w : WRel (Rename g x) := fun z v => rename_def s (.const _ _) (.const _ _) z v
  obtain ⟨h,z⟩ := table s (J:=Rename g x) w b e
  refine ⟨h,c,?_⟩
  intro k i v
  rw [Image,lookup,z]
  constructor
  · rintro ⟨p,_,_,_,q,f⟩
    obtain ⟨rfl,rfl⟩ := pair_split q
    obtain ⟨_,_,q,t,m⟩ := (r _).mp p
    obtain ⟨rfl,rfl⟩ := pair_split q
    exact ⟨(before_mem l o _).mp t,m,f⟩
  rintro ⟨y,n,p⟩
  refine ⟨(r _).mpr ⟨_,_,rfl,(before_mem l o _).mpr y,n⟩,?_,_,_,rfl,p⟩
  rcases p with ⟨_,rfl⟩|⟨_,q⟩
  · exact (c.pos.onto _).mpr ⟨_,c.initial s n⟩
  exact (c.pos.onto _).mpr ⟨_,q⟩

variable (r₀ : AddressMap x u a d g e h)
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.single (k : Obj A) : Single (Image h k) := by
  intro i y z r t
  obtain ⟨_,n,f⟩ := (r₀.eq _ _ _).mp r
  have o := member_ord r₀.ord n
  rcases f with ⟨l,rfl⟩|⟨l,q⟩ <;> rcases ((r₀.eq _ _ _).mp t).2.2 with ⟨w,rfl⟩|⟨w,p⟩
  · rfl
  · exact (opposite o w l).elim
  · exact (opposite o l w).elim
  exact r₀.pos.domain.single q p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.fixed (l : Le k a) (m : mem i x) : Image h k i i :=
  (r₀.eq _ _ _).mpr ⟨l,r₀.ord.1 _ r₀.first _ m,.inl ⟨m,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.full (l : Le k a) (m : mem i u) : ∃ v, Image h k i v := by
  rcases SetTree.Build.compare _ _ (member_ord r₀.ord r₀.first) (member_ord r₀.ord m) with q|q|q
  · obtain ⟨_,p,_⟩ := r₀.total l m (.inr (.inl q))
    exact ⟨_,(r₀.eq _ _ _).mpr ⟨l,m,.inr ⟨.inl q,p⟩⟩⟩
  · obtain ⟨_,p,_⟩ := r₀.total l m (.inr (.inr q))
    exact ⟨_,(r₀.eq _ _ _).mpr ⟨l,m,.inr ⟨.inr q,p⟩⟩⟩
  exact ⟨_,r₀.fixed l q⟩

#print axioms Layout.addresses
#print axioms AddressMap.full
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
