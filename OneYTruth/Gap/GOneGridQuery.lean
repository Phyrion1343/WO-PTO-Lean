import OneYTruth.Gap.GOneGridAxis

/-! Bounds and definitions for the two regions of the sparse chart. -/
namespace OmegaY.PTO.Gap.Thin.GOne
open Function Reduct RowRec BoundedDef HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section
open HullTriangle (exOrd mark rank_def)

theorem strip_small {b z : X → O H} {m : X → Num V}
    (v : Term Γ (fun t => mark (b t))) (w : Term Γ (fun t => (m t).val))
    (p : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => strip (b t) (m t) = z t) := by
  have r := (HeadClock.Point.of_digit (x := b) v).split
  have d : Def V (up Γ (digit H))
      (fun t => add H t.2 (HeadClock.cast H (m t.1)) = z t.1) :=
    add_def (x := Prod.snd) (y := fun t => HeadClock.cast H (m t.1)) (z := fun t => z t.1)
      (Term.snd _ _) (w.fst _) (p.fst _)
  exact r.bind (HeadClock.digit_bound H) d

theorem low_small {b : X → O H} {m : X → Num V} {d z : X → Axis H}
    (v : Term Γ (fun t => mark (b t))) (w : Term Γ (fun t => (m t).val))
    (p : BoundedDef.Point H Γ d) (q : BoundedDef.Point H Γ z) :
    Def V Γ (fun t => Low (b t) (m t) (d t) (z t)) := by
  refine exOrd ?_
  intro Y Δ π h y e
  have eb : BoundedDef.Point H Δ (fun t => (b (π t)).val) := Eval.axis (h.term v)
  have ey : BoundedDef.Point H Δ (fun t => (y t).val) := Eval.axis e
  refine (((Eval.axis_lt (h.point p) eb).and (Eval.axis_eq (h.point p) ey)).or
    ((Eval.axis_eq (h.point p) (Eval.constAxis (a H))).and
       (HullTriangle.eq_mark (x := b ∘ π) (y := y) (h.term v) e))).and ?_
  have d₁ : Def V Δ (fun t => ∃ r s : O H, strip (b (π t)) (m (π t)) = r ∧
      HullTriangle.rank r (y t) = s ∧ s.val = z (π t)) := by
    refine exOrd ?_
    intro Z Θ ρ j r u
    refine exOrd ?_
    intro W Λ τ k s g
    let a := h.trans (j.trans k)
    exact (strip_small (b := b ∘ π ∘ ρ ∘ τ) (m := m ∘ π ∘ ρ ∘ τ) (z := r ∘ τ)
      (a.term v) (a.term w) (k.term u)).and
      ((rank_def (x := r ∘ τ) (y := y ∘ ρ ∘ τ) (z := s)
        (k.term u) ((j.trans k).term e) g).and
         (Eval.axis_eq (Eval.axis (a := fun t => (s t).val) g) (a.point q)))
  exact d₁.congr fun _ => by simp

theorem place_small (l : Num V) {s : X → Idx H} {u : X → Num V} {z : X → Axis H}
    (p : Var H Γ s) (w : Term Γ (fun t => (u t).val)) (q : BoundedDef.Point H Γ z) :
    Def V Γ (fun t => Place l (s t) (u t) (z t)) := by
  refine Def.existsNum H ?_
  intro Y Δ π h m e
  let t := p.comp h
  have d : BoundedDef.Point H Δ (fun y => number H (m y)) := Eval.axis e
  refine (Eval.axis_eq (t.digits 0) d).and (Def.or ?_ ?_)
  · refine exOrd ?_
    intro Z Θ ρ j b a
    let k := h.trans j
    exact (Eval.axis_eq (k.point p.target) (Eval.axis (a := fun t => (b t).val) a)).and
      ((Eval.num_eq (Eval.number H (a := u ∘ π ∘ ρ) (k.term w))
        (Eval.number H (a := fun _ => l) (Term.const _))).and
        (low_small (b := b) (m := m ∘ ρ) a (j.term e) (k.point (p.digits 1)) (k.point q)))
  exact (Eval.axis_eq t.target (Eval.constAxis (a H))).and
    ((Eval.num_eq (Eval.number H (a := u ∘ π) (h.term w))
      (offset_def (i := m) (bump H l) e)).and (Eval.axis_eq (h.point q) (t.digits 1)))

end
#print axioms place_small
end OmegaY.PTO.Gap.Thin.GOne
