import OneYTruth.WeakTR.PortInsertionOwners

/-! Construct the new display for a common template, with the old tickets restricted to surviving local rows. -/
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

include tgt cutr

theorem Insertion.payload :
    Payload (AppendMap D v g' g) bound reds' p₂ l₂ W₁ l₃ := by
  have sp := ins.spine s sh dv at₀
  have cut := ins.kept s tgt
  have old := dv.audience.spine
  have ou := member_ord dv.raw.tree.ord ins.tip.1.1
  have owned {i x c} (n : mem i v) (t : Owned f' i x c) : Owned W₁ i x c :=
    fun _ _ => (sh.earlier_link s n).trans (t _ _)
  constructor
  · intro i y j x k p t a l
    have e := (sp.ends p).2
    rcases p with ⟨m,q⟩|⟨_,p,q⟩
    · have n := (old.lt q at₀).mp m
      have w := ou.1 _ n _ (Belongs.before tgt.tree e a)
      obtain ⟨c,r⟩ := AppendMap.before_right t w (offset_suffix s ins.sc)
      obtain ⟨z,b⟩ := dv.payload.1 q r (cut.belongs n a) ((cut.kind n).mp l)
      unfold ChipView
      rw [cutr.test w]
      constructor
      · intro g
        obtain ⟨q,u,w⟩ := z g
        exact ⟨(sh.earlier_kind s m).mpr q,(sh.earlier_size s m).mpr u,owned m w⟩
      intro g
      obtain ⟨q,_,⟨o,_,h,r⟩,u,w⟩ := b g
      exact ⟨(sh.earlier_kind s m).mpr q,_,⟨o,_,(sh.earlier_size s c).mpr h,r⟩,
        (sh.earlier_size s m).mpr u,owned m w⟩
    have no := ins.owner_late s q a
    obtain ⟨_,_,e',⟨o,_,h,r⟩,z,w⟩ := tgt.chip e a.chip
    obtain rfl := Belongs.unique tgt.tree.single tgt.data.single e' a
    obtain ⟨_,p',q'⟩ := t.resolve_left (fun h => no ((old.lt h.2 at₀).mp h.1))
    exact ⟨fun b => (no ((cutr _).mp b).2).elim,fun _ => ⟨(sh.kind s p).mp ((ins.kind s q).mpr l),
      _,⟨o,_,ins.suffix_size s call₀ sh dv at₀ ob available p' q' h,r⟩,
      ins.suffix_size s call₀ sh dv at₀ ob available p q z,
      ins.suffix_owned s call₀ sh dv at₀ ob available p q t w⟩⟩
  intro i y j x p t a l
  have e := (sp.ends p).2
  rcases p with ⟨m,q⟩|⟨_,p,q⟩
  · have n := (old.lt q at₀).mp m
    have w := ou.1 _ n _ (ViaT.before tgt.tree e a)
    obtain ⟨_,r⟩ := AppendMap.before_right t w (offset_suffix s ins.sc)
    obtain ⟨q,z,h⟩ := dv.payload.2 q r (cut.viaT n a) ((cut.kind n).mp l)
    exact ⟨(sh.earlier_kind s m).mpr q,(sh.earlier_size s m).mpr z,owned m h⟩
  obtain ⟨_,_,_,z,_,r,w⟩ := tgt.exitT e l
  obtain rfl := ViaT.unique tgt.tree.single r a
  exact ⟨(sh.kind s p).mp ((ins.kind s q).mpr l),
    ins.suffix_size s call₀ sh dv at₀ ob available p q z,
    ins.suffix_owned s call₀ sh dv at₀ ob available p q t w⟩

include cuth

theorem Insertion.display (low : mem u homes → mem m b) :
    Display op cost k₀ (AppendMap D v g' g) b bound Θ₀ cap
      d' p₂ W₀ l₂ homes' reds' tickets e' p₃ W₁ l₃ :=
  ⟨tgt,ins.localRows s call₀ cutr dv.rows cuth tgt low,
    ins.tickets_kept s call₀ dv.staff cutr cuth dv.bill tgt,
    ins.staff s call₀ dv.staff cutr,sh.tables s,ins.audience s call₀ cutr sh dv at₀,
    ins.links s call₀ sh dv at₀ cuth tgt ob available,
    ins.sizes s call₀ cutr sh dv at₀ cuth tgt ob available,
    ins.letters s call₀ cutr sh dv at₀ cuth tgt ob available,
    ins.payload s call₀ cutr sh dv at₀ tgt ob available⟩

#print axioms Insertion.display

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
