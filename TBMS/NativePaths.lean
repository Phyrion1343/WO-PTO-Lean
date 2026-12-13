import Mathlib.Logic.Relation
import TBMS.NativeErasure

namespace TBMS.Native

open Relation

theorem fs_zero_eq_prefix_or {p b : Expr} {c : Column} (h : fs (p.snoc c) 0 = some b) :
    b = p ∨ ∃ d, b = p.snoc d := by
  cases c with
  | nil => exact Or.inl (Option.some.inj h).symm
  | snoc c v t =>
    rw [fs] at h
    split at h
    · exact Or.inl (expandSuccessor_zero_eq h)
    · cases ht : fs t 0 with
      | none => simp [ht] at h
      | some d =>
        have hb : replaceHeight p c v d = b := by simpa [ht] using h
        exact Or.inr ⟨_, hb.symm⟩

/-- Keeping a prefix fixed, defined zero steps eventually erase the entire
final physical column. The carrier hypothesis states only local progress at
zero and closure of that child; accessibility at positive indices is not
assumed. -/
theorem erase_final_column (D : Expr → Prop)
    (progress : ∀ x, D x → x ≠ .nil → ∃ y, fs x 0 = some y ∧ D y)
    (p : Expr) (c : Column) (hc : D (p.snoc c)) :
    TransGen ZeroStep p (p.snoc c) := by
  obtain ⟨b, hb, hm⟩ := progress _ hc (by simp)
  have edge : ZeroStep b (p.snoc c) := ⟨by simp, hb⟩
  rcases fs_zero_eq_prefix_or hb with rfl | ⟨d, rfl⟩
  · exact .single edge
  · exact (erase_final_column D progress p d hm).tail edge
termination_by (p.snoc c).mass
decreasing_by exact fs_zero_mass_lt _ edge.1 edge.2

theorem zero_path_to_native {a b : Expr} (h : TransGen ZeroStep b a) :
    TransGen Step (.finite b) (.finite a) := by
  induction h with
  | single hs => exact .single (.finite _ _ 0 hs.1 hs.2)
  | tail _ hs ih => exact ih.tail (.finite _ _ 0 hs.1 hs.2)

section Prefix

variable (D : Expr → Prop)
variable (progress : ∀ x, D x → x ≠ .nil → ∃ y, fs x 0 = some y ∧ D y)
include progress

theorem zero_path_closed {a b : Expr} (path : ReflTransGen ZeroStep b a) (ha : D a) : D b := by
  induction path with
  | refl => exact ha
  | tail _ h ih =>
    obtain ⟨z, hz, hm⟩ := progress _ ha h.1
    exact ih ((Option.some.inj (hz.symm.trans h.2)) ▸ hm)

theorem erase_suffix (p : Expr) (cs : List Column) (h : D (cs.foldl Expr.snoc p)) :
    ReflTransGen ZeroStep p (cs.foldl Expr.snoc p) := by
  induction cs generalizing p with
  | nil => exact .refl
  | cons c cs ih =>
    have tail := ih (p.snoc c) h
    have hc := zero_path_closed D progress tail h
    exact (erase_final_column D progress p c hc).to_reflTransGen.trans tail

theorem erase_suffix_native (p : Expr) (cs : List Column) (h : D (cs.foldl Expr.snoc p)) :
    ReflTransGen Step (.finite p) (.finite (cs.foldl Expr.snoc p)) := by
  have path := erase_suffix D progress p cs h
  rcases reflTransGen_iff_eq_or_transGen.mp path with he | hp
  · rw [he]
  · exact (zero_path_to_native hp).to_reflTransGen

theorem successor_children_nested {p : Expr} {c : Column} {i j : Nat} (hij : i ≤ j)
    {a b : Expr} (ha : expandSuccessor p c i = some a) (hb : expandSuccessor p c j = some b)
    (hm : D b) : ReflTransGen Step (.finite a) (.finite b) := by
  induction hij generalizing b with
  | refl =>
    have he := Option.some.inj (ha.symm.trans hb)
    rw [he]
  | step _ ih =>
    obtain ⟨q, cs, hq, rfl⟩ := expandSuccessor_succ_prefix hb
    have path := erase_suffix D progress q cs hm
    exact (ih hq (zero_path_closed D progress path hm)).trans (erase_suffix_native D progress q cs hm)

end Prefix

end TBMS.Native
