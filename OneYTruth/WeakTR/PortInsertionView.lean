import OneYTruth.WeakTR.PortInsertionMaps

/-! Installation preserves the stretched prefix and adds foreign columns at unit spacing. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

variable (call₀ : Ordinary l₀ u) (st : Staff k₀ d p₀ f l₀ reds)
    (cutr : Within reds u reds')
include call₀

variable (sh : Insertion e p₁ f' l₁ v h' m r p₄ W₂ l₄ g' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u) (cuth : Within homes u homes') (tgt : Frame d' p₂ W₀ l₂)
    (ob : IsOrd b) (available : mem u homes → SizeAt f u b)
omit call₀
include sh dv at₀

include call₀ ob available

include tgt cuth
theorem Insertion.links :
    RowLinks (AppendMap D v g' g) b homes' tickets W₀ l₂ W₁ := by
  rintro i y j w (⟨a,p⟩|⟨_,p,t⟩) q
  · have cut := ins.kept s tgt
    have n := (dv.audience.spine.lt p at₀).mp a
    rw [sh.earlier_link s a,dv.links p ((cut.ordinary n).mp q)]
    constructor
    · rintro ⟨_,_,l,t,h⟩
      have b := (dv.audience.spine.lt h at₀).mpr
        (cut.small₀ _ _ _ n l)
      exact ⟨_,_,(cut.link n).mpr l,(cuth.place n).mpr t,.inl ⟨b,h⟩⟩
    rintro ⟨_,_,l,t,r⟩
    exact ⟨_,_,(cut.link n).mp l,(cuth.place n).mp t,
      (AppendMap.before_right r (cut.small₁ _ _ _ n l) (offset_suffix s ins.sc)).2⟩
  have no : ¬mem y homes' := fun h => (offset_suffix s ins.sc).lower t ((cuth _).mp h).2
  rw [ins.suffix_links s call₀ sh dv at₀ ob available p t]
  simp_rw [Position.away no]
  constructor
  · exact fun ⟨_,x,h⟩ => ⟨_,_,x,rfl,h⟩
  rintro ⟨_,_,x,rfl,h⟩
  exact ⟨_,x,h⟩

include cutr

theorem Insertion.sizes :
    RowSizes (AppendMap D v g' g) b bound homes' reds' tickets W₀ l₂ W₁ l₃ := by
  rintro i y (⟨a,p⟩|⟨_,p,t⟩) q
  · have cut := ins.kept s tgt
    have n := (dv.audience.spine.lt p at₀).mp a
    obtain ⟨r,h,k⟩ := dv.sizes p ((cut.ordinary n).mp q)
    unfold Blue at h ⊢
    simp_rw [cuth.test n,cutr.test n,sh.earlier_size s a,cut.size n,
      sh.earlier_kind s a,cut.kind n]
    exact ⟨r,h,k⟩
  have no := (offset_suffix s ins.sc).lower t
  exact ⟨fun h => (no ((cutr _).mp h).2).elim,fun h => (no ((cuth _).mp h.1).2).elim,
    fun _ => ⟨fun _ k => (sh.kind s p).mp ((ins.kind s t).mpr k),
      fun _ => ins.suffix_size s call₀ sh dv at₀ ob available p t⟩⟩

theorem Insertion.letters :
    RowLetters (AppendMap D v g' g) b bound homes' reds' tickets W₀ l₂ W₁ := by
  rintro i y h w (⟨a,p⟩|⟨_,p,t⟩) q r k
  · have cut := ins.kept s tgt
    have n := (dv.audience.spine.lt p at₀).mp a
    have l := ((sh.keep s).word a).mp r
    obtain ⟨r,z,k⟩ := dv.letters p ((cut.ordinary n).mp q) l (((ins.keep s).word n).mp k)
    simp_rw [cuth.test n,cutr.test n,cut.size n]
    exact ⟨r,z,k⟩
  have no := (offset_suffix s ins.sc).lower t
  exact ⟨fun h => (no ((cuth _).mp h).2).elim,fun h => (no ((cutr _).mp h).2).elim,
    fun _ => (ins.compare s call₀ sh dv at₀ ob available p t r k).2.1⟩

#print axioms Insertion.links
#print axioms Insertion.sizes
#print axioms Insertion.letters

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
