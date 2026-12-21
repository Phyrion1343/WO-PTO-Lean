import OneYTruth.WeakTR.PortWakePoints

/-! §6.3. Truncation at a limit keeps every intermediate column on the old lower chains. -/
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

theorem Woken.at_head :
    Link f' i u x ↔ Span (zero A) e i ∧ Link f i u x := by
  have tab := wk.tables s
  obtain ⟨_,p⟩ := (tab.full.2 _ wk.at_root).exists
  rw [Link.address tab.words p,Link.address wk.src.words wk.old]
  exact (wk.kept s p).2.at_pos wk.full wk.head.1.finish

theorem Woken.head_chains (tip : Register.Later u d) (h₀ : Link f' j u x) :
    mem x u ∧ Meets f' j u x ∧ Trace (lookup p₂) u x ∧
      ∃ r, Capacity f' l₂ x r ∧ Le j r := by
  obtain ⟨v,y⟩ := (wk.at_head s).mp h₀
  have old := wk.keep s
  have lt := (wk.src.prior _ _ _ y).2
  have low : WRel (fun i v : Obj A => i = v) := fun a b => Defined.arithmetic s (a.eq b)
  have sg : Single (fun i v : Obj A => i = v) := fun _ _ _ a b => a.symm.trans b
  refine ⟨lt,?_,?_,?_⟩
  · intro k a b
    have inside : Internal (Link f k) d :=
      fun _ _ m t => wk.src.tree.ord.1 _ m _ (wk.src.prior _ _ _ t).2
    refine (wk.src.chains _ _ _ y k a b).lift s inside wk.last (link_low s _ _) low
      (link_low s _ _) sg rfl rfl ?_
    rintro i z _ n p _ _ rfl
    refine ⟨_,rfl,Trace.edge ?_⟩
    rcases tip.2 _ n with m|rfl
    · obtain ⟨_,l,q⟩ := p
      exact ⟨_,(old.word m).mpr l,q⟩
    exact (wk.at_head s).mpr ⟨⟨a,.inl (Le.down v.2 wk.head.1.finish b)⟩,p⟩
  · refine (wk.src.path _ _ _ y).lift s wk.src.tree.inside wk.last wk.src.tree.low low
      (wk.tables s).tree.low sg rfl rfl ?_
    rintro i z _ n p _ _ rfl
    refine ⟨_,rfl,Trace.edge ?_⟩
    rcases tip.2 _ n with m|rfl
    · exact (old.parent m).mpr p
    exact (wk.bottom s).mpr p
  obtain ⟨_,m,q⟩ := wk.src.targets _ _ _ y
  have rep := wk.old_part s
  have t : Stay u x x := ⟨lt,rfl⟩
  refine ⟨_,?_,q⟩
  rcases m with ⟨k,o,_,b,n⟩|⟨k,b⟩
  · exact .inl ⟨rep.kind t k,o,_,rep.size t b,n⟩
  exact .inr ⟨rep.kind t k,rep.size t b⟩

theorem Woken.new_chains (m : Offset g i v) (n : i ≠ zero A) (q : Link f' j v x) :
    mem x v ∧ Meets f' j v x ∧ Trace (lookup p₂) v x ∧
      ∃ r, Capacity f' l₂ x r ∧ Le j r := by
  have tab := wk.tables s
  have sf := offset_suffix s wk.add
  obtain ⟨z,t,a⟩ := q
  obtain ⟨_,w,_,k⟩ := wk.real_part s m n t
  have ow := filled tab.full t w
  obtain ⟨l,rfl⟩ := (ow _ _).mp ⟨_,t,a⟩
  have b := (sf.into m).1
  have o := wk.cfg.parent.preorder s
  have p := (at_zero (member_ord o.ord b)).resolve_left (Ne.symm n)
  refine ⟨(sf.lt wk.first m).mp p,?_,?_,_,.inl ⟨wk.normal,wk.height s⟩,
    Le.chain l.2 k wk.cfg.high⟩
  · intro y h r
    exact .edge ((ow _ _).mpr ⟨⟨h,.inl (Le.down l.2 w.1.finish r)⟩,rfl⟩)
  refine (wk.cfg.parent.trace b).lift s o.inside b o.low sf.low tab.tree.low sf.single
    m wk.first ?_
  intro j y z h r _ _ v
  obtain ⟨_,p⟩ := sf.total _ (o.inside _ _ h r)
  exact ⟨_,p,.edge (wk.parent v p r)⟩

#print axioms Woken.head_chains
#print axioms Woken.new_chains

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
