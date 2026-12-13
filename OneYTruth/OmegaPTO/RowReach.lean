import OneYTruth.OmegaPTO.RowLanding
import OmegaY.Expansion.LegalDynamics

/-! Literal same-length decreases in the actual expansion dynamics.
One positive-copy expansion supplies the decreased prefix and finitely
many zero-copy deletions expose that prefix. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr Desc next)

variable {front : List Nat} {last N : Nat} {s : Expr}

theorem prepare_word (h : Legal (front ++ [last])) (l : 1 < last) :
    Nonempty (Preparation front last) := by
  rcases h with e | ⟨rest,e,hr⟩
  · simp at e
  cases front with
  | nil =>
    simp at e
    omega
  | cons a b =>
    simp only [List.cons_append,List.cons.injEq] at e
    rw [e.1]
    exact preparation_total _ _ (fun i hi => hr i (by rw [← e.2]; simp [hi])) l

theorem lower_one (e : s.val = front ++ [last]) (l : 1 < last) :
    ∃ t : Expr, t.val = front ++ [last - 1] ∧ Desc t s := by
  obtain ⟨prep⟩ := prepare_word (e ▸ s.property) l
  have run := Dynamics.next_run s 1
  rw [e] at run
  have pre := prep.decremented_prefix_of_expand l (by decide) run
  let t := Dynamics.take (next s 1) (front ++ [last-1]).length
  have eq : t.val = front ++ [last-1] := (List.prefix_iff_eq_take.mp pre).symm
  have path : Dynamics.Path s t :=
    (Dynamics.Path.single s 1).trans (Dynamics.path_take _ _)
  refine ⟨t,eq,path.eq_or_desc.resolve_left ?_⟩
  intro h
  rw [h,e] at eq
  simp at eq
  omega

theorem lower_to (e : s.val = front ++ [last]) (p : 0 < N) (l : N < last) :
    ∃ t : Expr, t.val = front ++ [N] ∧ Desc t s := by
  induction last using Nat.strongRecOn generalizing s with
  | ind last ih =>
    obtain ⟨t,h,d⟩ := lower_one e (by omega)
    rcases lt_or_eq_of_le (show N ≤ last-1 by omega) with a|a
    · obtain ⟨b,hb,db⟩ := ih (last-1) (by omega) h a
      exact ⟨b,hb,db.trans d⟩
    · exact ⟨t,by rw [a,h],d⟩

theorem generated_lower (g : Dynamics.Generated s) (e : s.val = front ++ [last])
    (p : 0 < N) (l : N < last) :
    ∃ t : Expr, t.val = front ++ [N] ∧ Desc t s ∧ Dynamics.Generated t := by
  obtain ⟨t,v,d⟩ := lower_to e p l
  obtain ⟨k,h⟩ := g
  exact ⟨t,v,d,k,h.trans (Dynamics.Path.of_desc d)⟩

theorem back_of_top {A : Mountain} {t : (Frame.ofMountain A).Node}
    (none : (Frame.ofMountain A).upper t = Option.none) :
    (A[t.1.val]?).bind Array.back? = some ((Frame.ofMountain A).cell t) := by
  rcases t with ⟨⟨c,hc⟩,⟨i,hi⟩⟩
  change c < A.size at hc
  change i < A[c].size at hi
  have l : ¬ i + 1 < A[c].size := by
    intro l
    simp [Frame.upper,Frame.ofMountain,l] at none
  have e : i = A[c].size - 1 := by omega
  change (A[c]?).bind Array.back? = some A[c][i]
  rw [Array.getElem?_eq_getElem hc,Option.bind_some,Array.back?_eq_getElem?,← e,
    Array.getElem?_eq_getElem hi]

theorem top_eq (prep : Preparation front last) {t : (Frame.ofMountain prep.initial).Node}
    (c : t.1.val = front.length) (none : (Frame.ofMountain prep.initial).upper t = Option.none) :
    prep.lastTop = (Frame.ofMountain prep.initial).cell t := by
  have e := back_of_top none
  rw [c,prep.initial_top] at e
  exact Option.some.inj e

variable {A : Mountain}
theorem final_bottom (h : build (front ++ [last]) = .ok A) (n : (Frame.ofMountain A).Normal)
    {y : Fin (Frame.ofMountain A).width} (e : y.val = front.length) :
    (Frame.ofMountain A).value (bottom n y) = last := by
  obtain ⟨u,c,_,_,_,v⟩ := build_last_bottom_node h
  have eq : bottom n y = u := by
    apply Executable.ref_injective
    rw [c]
    change Ref.mk y.val 1 = _
    rw [e]
  rwa [eq]

end OmegaY.PTO

#print axioms OmegaY.PTO.generated_lower

