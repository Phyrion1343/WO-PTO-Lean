import OneYTruth.WeakTR.PortInsertionCompare

/-! Real letters and lengths on each side of the insertion boundary. -/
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

omit call₀ ob available sh dv at₀ [Nonempty N] [Nonempty R] in
theorem Insertion.earlier_kind (a : mem y u) : Kind l₂ y i ↔ Kind l₀ y i := by
  unfold Kind
  simp_rw [(ins.keep s).label a]

omit call₀ ob available sh dv at₀ [Nonempty N] [Nonempty R] in
theorem Insertion.earlier_size (a : mem y u) : SizeAt W₀ y i ↔ SizeAt f y i := by
  unfold SizeAt
  simp_rw [(ins.keep s).word a]

omit call₀ ob available sh dv at₀ [Nonempty N] [Nonempty R] in
theorem Insertion.earlier_link (a : mem y u) : Link W₀ j y x ↔ Link f j y x := by
  unfold Link
  simp_rw [(ins.keep s).word a]

omit call₀ ob available ins sh dv at₀ s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AppendMap.before_right (p : AppendMap D v g' g j y)
    (n : mem y u) (lo : Suffix (Offset g) u r d') : mem j v ∧ D j y := by
  exact p.resolve_right (fun ⟨_,_,a⟩ => lo.lower a n)

theorem Insertion.suffix_links (p : Offset g' i j) (q : Offset g i y) :
    Link W₁ a j z ↔ ∃ x, Link W₀ a y x ∧ AppendMap D v g' g z x := by
  have w := (sh.tables s).words
  have t := (ins.tables s).words
  obtain ⟨_,l⟩ := ((sh.tables s).full.2 _ (sh.sc.bound p).2.2).exists
  obtain ⟨_,n⟩ := ((ins.tables s).full.2 _ (ins.sc.bound q).2.2).exists
  have r := (ins.compare s call₀ sh dv at₀ ob available p q l n).2.2 a a (.inr rfl) z
  simp_rw [Link.address w l,Link.address t n]
  exact r

theorem Insertion.suffix_size (p : Offset g' i j) (q : Offset g i y) (r : SizeAt W₀ y a) :
    SizeAt W₁ j a := by
  obtain ⟨_,l⟩ := ((sh.tables s).full.2 _ (sh.sc.bound p).2.2).exists
  obtain ⟨_,n,t⟩ := r
  obtain ⟨_,u,w⟩ := (ins.compare s call₀ sh dv at₀ ob available p q l n).1
  obtain rfl := SizeAt.unique (ins.tables s).words ⟨_,n,w⟩ ⟨_,n,t⟩
  exact ⟨_,l,u⟩

#print axioms Insertion.suffix_size

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
