import Mathlib.Logic.Relation
import Mathlib.Order.RelClasses

/-! Common-root comparison for indexed expansion. All assumptions on children
are local to the descendants of the specified root. Relations point from the
child to the parent, as in the BMS accessibility theorem. -/
namespace TBMS

open Relation

variable {α : Type*} {step : α → α → Prop} {root : α}

abbrev Descendant (step : α → α → Prop) (root : α) :=
  {x : α // ReflTransGen step x root}

def NestedAt (step : α → α → Prop) (p : α) : Prop :=
  ∀ ⦃x y⦄, step x p → step y p → ReflTransGen step x y ∨ ReflTransGen step y x

theorem comparable_of_common_root (ha : Acc step root)
    (hn : ∀ p, ReflTransGen step p root → NestedAt step p)
    {x y : α} (hx : ReflTransGen step x root) (hy : ReflTransGen step y root) :
    ReflTransGen step x y ∨ ReflTransGen step y x := by
  induction ha generalizing x y with
  | intro p _ ih =>
    rcases hx.cases_tail with rfl | ⟨u, hxu, hup⟩
    · exact Or.inr hy
    rcases hy.cases_tail with rfl | ⟨v, hyv, hvp⟩
    · exact Or.inl (hxu.tail hup)
    rcases hn p .refl hup hvp with huv | hvu
    · exact ih v hvp (fun z hz => hn z (hz.tail hvp)) (hxu.trans huv) hyv
    · exact ih u hup (fun z hz => hn z (hz.tail hup)) hxu (hyv.trans hvu)

theorem descendant_accessible (ha : Acc step root)
    {x : α} (hx : ReflTransGen step x root) : Acc step x := by
  rcases reflTransGen_iff_eq_or_transGen.mp hx with rfl | h
  · exact ha
  · exact ha.inv_of_transGen h

/-- Reachability alone gives the well-order once accessibility and local
nesting have been established. Each predecessor in this theorem is a
nonempty path of the original relation. -/
theorem isWellOrder_descendant_paths (ha : Acc step root)
    (hn : ∀ p, ReflTransGen step p root → NestedAt step p) :
    IsWellOrder (Descendant step root) (fun x y => TransGen step x.val y.val) where
  wf := ⟨fun x => InvImage.accessible Subtype.val (descendant_accessible ha x.property).transGen⟩
  trichotomous x y hxy hyx := by
    rcases comparable_of_common_root ha hn x.property y.property with h | h
    · rcases reflTransGen_iff_eq_or_transGen.mp h with eq | h
      · exact Subtype.ext eq.symm
      · exact (hxy h).elim
    · rcases reflTransGen_iff_eq_or_transGen.mp h with eq | h
      · exact Subtype.ext eq
      · exact (hyx h).elim

variable {lt : α → α → Prop} [Std.Irrefl lt] [IsTrans α lt]

theorem descendant_lt_iff_path (ha : Acc step root)
    (hn : ∀ p, ReflTransGen step p root → NestedAt step p)
    (decreases : ∀ ⦃p c⦄, ReflTransGen step p root → step c p → lt c p)
    (x y : Descendant step root) : lt x.val y.val ↔ TransGen step x.val y.val := by
  have pathStrict {a b : α} (h : TransGen step a b) :
      ReflTransGen step b root → lt a b := by
    induction h with
    | single hs => exact fun hb => decreases hb hs
    | tail _ hs ih =>
      intro hb
      exact trans_of lt (ih (.head hs hb)) (decreases hb hs)
  refine ⟨fun h => ?_, fun h => pathStrict h y.property⟩
  rcases comparable_of_common_root ha hn x.property y.property with hxy | hyx
  · rcases reflTransGen_iff_eq_or_transGen.mp hxy with he | hp
    · exact (irrefl_of lt _ (he ▸ h)).elim
    · exact hp
  · rcases reflTransGen_iff_eq_or_transGen.mp hyx with he | hp
    · exact (irrefl_of lt _ (he ▸ h)).elim
    · exact (irrefl_of lt _ (trans_of lt h (pathStrict hp x.property))).elim

theorem isWellOrder_descendant_comparison (ha : Acc step root)
    (hn : ∀ p, ReflTransGen step p root → NestedAt step p)
    (decreases : ∀ ⦃p c⦄, ReflTransGen step p root → step c p → lt c p) :
    IsWellOrder (Descendant step root) (fun x y => lt x.val y.val) := by
  have eq : (fun x y : Descendant step root => lt x.val y.val) =
      (fun x y => TransGen step x.val y.val) :=
    funext₂ fun x y => propext (descendant_lt_iff_path ha hn (lt := lt) @decreases x y)
  rw [eq]
  exact isWellOrder_descendant_paths ha hn

end TBMS
