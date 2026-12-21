import OneYTruth.WeakTR.PortRightColdLink

/-! Full column contents after an ordinary cut, including the external letter at the first row. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (zero A) r b g e h b' g' e' h')
include jt

variable (pay : OrdinaryCopy d p₀ f l₀ u x r c t b g h e p₂ W₀ l₂)
    (tight : ∀ k m, lookup t k m → Register.Later m r)
include pay tight

omit jt pay tight s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TopTag.same (v₀ : TopTag l₀ i z) (h : ∀ t, Kind l₂ v t ↔ Kind l₀ i t) :
    TopTag l₂ v z := by
  unfold TopTag Chip
  simp only [h]
  exact v₀

theorem JointStep.cold_rows (p : Twin D g g' v w) :
    ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  obtain ⟨k,i,j,p,q,d₀⟩ := p
  have l := (jt.sm.coordinates p).1
  have n := (jt.lg.coordinates q).2.1
  have h₀ := jt.actual s q
  obtain ⟨z,k₀,k₁,k₂,r₀,a₀,t₀,b₀,c₀,e₀⟩ := jt.src.rows d₀
  obtain ⟨z',r₁,a₁⟩ := (pay.sizes s (jt.sm.origin s p)).mpr ⟨z,r₀,a₀⟩
  refine ⟨_,_,_,_,r₁,a₁,t₀,jt.mv.ordinary_stats h₀ l n b₀,
    c₀.same (fun _ => pay.toBlockCopy.kind s p),?_⟩
  intro m y t
  by_cases z₀ : ∃ i, y = Addr i
  · obtain ⟨j',rfl⟩ := z₀
    obtain ⟨_,e,f⟩ := jt.cold_link s pay tight p q d₀ ⟨_,r₁,t⟩
    exact .inr ⟨_,_,rfl,e,f⟩
  obtain ⟨a₀',b₀'⟩ := pay.letter s p r₁ r₀ t (fun i h => z₀ ⟨_,h⟩)
  rcases e₀ _ _ a₀' with ⟨rfl,rfl,rfl,edge⟩|⟨_,_,e,_⟩
  · refine .inl ⟨rfl,rfl,rfl,jt.mv.ordinary_leg h₀ (jt.base_copy l) l n ?_ edge⟩
    by_cases a : j = x'
    · obtain rfl : i = x := jt.src.inj (a ▸ d₀) jt.cut
      rcases at_zero (l.ord jt.sm.count) with e|h
      · exact .inr (.inr e.symm)
      obtain ⟨m,b₁⟩ := pay.lst.2.2.1 _ ⟨h,l⟩
      exact .inr (.inl (Prices.later_le (tight _ _ b₁) (numeral_ord _ _)
        (b₀' m rfl h b₁) (pay.steps s).position))
    exact .inl a
  exact (z₀ ⟨_,e⟩).elim

theorem JointStep.cold_match :
    Matches ht₀ M ι₁ (Twin D g g') e p₂ W₀ l₂ := by
  refine ⟨pay.tgt,Twin.single jt.sm jt.lg jt.win,fun p => jt.ends s p,
    Twin.all jt.sm jt.lg jt.win,fun p q => Twin.lt jt.sm jt.lg jt.win p q,
    fun p => jt.bottom s pay.ed pay.path ?_ ?_ p,fun p => jt.cold_rows s pay tight p⟩
  · intro k i v y w t q l n z a
    exact jt.mv.ordinary_leg t q l n
      (z.elim (fun e => .inr (.inr e)) .inl) a
  intro k j v y w t q l n a
  exact jt.mv.ordinary_seam t q l n (pay.hit.pos pay.src.words).1 a
#print axioms JointStep.cold_match

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
