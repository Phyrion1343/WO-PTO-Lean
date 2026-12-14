import OneYTruth.Gap.NameMargins

/-!
# Multiplying an address by omega without enlarging its outer bound

On the last coordinate send (x,n) to ωx+n. Here ωx is given by
the old strip calculation. The sum is read by the disjoint-sum graph.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}


noncomputable def widen (H : HeadData V) (x : Index H k) (n : Num V) :=
  setLast H x (add H (split H (last H x) (zNum H)) (cast H n))

theorem add_under {x y : O H} (l : x < y) (s : ∀ z, z < y → next H z < y) (i : Num V) :
    add H x (cast H i) < y := by
  have d : Def V {fun i : Num V => i.val} (fun n => ¬add H x (cast H n) < y) := by
    let γ := ({fun i : Num V => i.val} : Set (Num V → U))
    have e : Point H γ (fun n => add H x (cast H n)) := add_def (Γ := up γ (digit H))
      (x := fun _ => x) (y := fun z => cast H z.1) (z := Prod.snd) (Term.const _)
      ((show Term γ (fun n => n.val) from .inl rfl).fst _) (Term.snd _ _)
    exact (e.bind (digit_bound H) (S := fun z => z.2 < y)
      (Def.mem (Term.snd _ _) (Term.const _))).neg
  by_contra ne
  obtain ⟨j,n,m⟩ := choose_min H (BoundedDef.numbers H) d ⟨i,ne⟩
  rcases Val.Bounded.decompose H ((H.numbers _).mp j.property) with zero'|⟨u,b,p⟩
  · apply n
    by_contra! t
    have h := (add_cut H x (cast H j) x).mp (l.trans_le t)
    exact (h.resolve_left (lt_irrefl _)).elim fun v d => zero' (digit H v) d.1
  let v : Num V := ⟨u,(H.numbers _).mpr ((omega_ord H).1 _ ((H.numbers _).mp j.property) _ b)⟩
  have h := s _ (not_not.mp (m v b))
  apply n
  by_contra! e
  rcases (add_cut H x (cast H j) _).mp (h.trans_le e) with t|⟨w,o,t⟩
  · exact (grows H x _).not_gt ((lt_next H _).trans t)
  have g : w ≤ cast H v := by
    rcases (p (digit H w)).mp o with f|f
    · exact le_of_lt (show w < cast H v from f)
    exact le_of_eq (obj_inj H (Subtype.ext f))
  exact ((strict H x).monotone g).not_gt (t ▸ lt_next H _)

theorem widen_lt {x y : Index H k} {i j : Num V}
    (l : x < y ∨ x = y ∧ cast H i < cast H j) :
    widen H x i < widen H y j := by
  rcases l with t|⟨rfl,t⟩
  · rcases compare H t with p|⟨p,m⟩
    · exact p _ _
    unfold widen
    rw [p]
    exact set_lt H ((add_under (split_lt H (.inl m)) (fun _ => split_limit H) _).trans_le
      (grows H _ _))
  exact set_lt H (strict H _ t)

theorem Input.widen_def {i j : X → Index H k} {n : X → Num V}
    (h : Input H Γ i) (p : Term Γ (fun x => (n x).val)) (r : Input H Γ j) :
    Def V Γ (fun x => widen H (i x) (n x) = j x) := by
  have a := (Point.of_digit (x := fun x => last H (i x)) (h.rest (Fin.last k))).split
  have d : Def V (up Γ (digit H)) (fun z => add H z.2 (cast H (n z.1)) = last H (j z.1)) :=
    add_def (x := Prod.snd) (y := fun z => cast H (n z.1)) (z := fun z => last H (j z.1))
      (Term.snd _ _) (p.fst _) ((r.rest (Fin.last k)).fst _)
  have f : Input H Γ (fun x => setLast H (i x) (last H (j x))) := by
    refine ⟨h.first,?_⟩
    intro t
    by_cases l : t = Fin.last k
    · simp only [setLast,ofLex_toLex,if_pos l]; exact r.rest _
    simp only [setLast,ofLex_toLex,if_neg l]
    exact h.rest _
  refine ((a.bind (digit_bound H) d).and (index_eq f r)).congr ?_
  intro x
  constructor
  · rintro ⟨s,b⟩
    unfold widen
    rw [s,b]
  intro t
  have e := congrArg (last H) t
  simp only [widen,last_set] at e
  exact ⟨e,by rw [← e]; exact t⟩

end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {d : S.Obj} {l : Num V}

theorem wide_product (q : Query S C) (o : Head.Ord P d)
    (h : PacketTower.Below P d (M.idx (gate H k l))) :
    ∃ b, Thin.Index.Times P M.head.omega d b ∧ PacketTower.Below P b (M.idx (gate H k l)) := by
  let R := fun i j v => ∃ u n, M.idx u = i ∧ (M.nat n).val = j ∧ widen H u n = v
  refine M.place_op q (mul := true) ⟨R,l,?_,?_,?_⟩ (omega_ord M.head) o
  · intro i j t
    obtain ⟨u,b,rfl⟩ := (M.below _ _).mp (h _ t.1)
    obtain ⟨n,rfl⟩ := M.numbers _ t.2
    exact ⟨widen H u n,(before_gate H (u := u)).mp b,u,n,rfl,rfl,rfl⟩
  · rintro i j i' j' u v _ _ t ⟨a,n,rfl,rfl,rfl⟩ ⟨b,m,rfl,rfl,rfl⟩
    apply widen_lt
    exact (or_congr (M.idx_mem _ _) (and_congr M.idx.injective.eq_iff M.nat_strict)).mp t
  intro X Γ i j v p r h
  refine some_index (H := H) (k := k) ?_
  intro Y Δ π incl t a
  let y := Term.snd Δ (BoundedDef.nat (V := V))
  exact (((((M.ord_query q a).eq (p.comp π incl)).fst BoundedDef.nat).and
    (((M.nat_query q (i := Prod.snd) y).eq ((r.comp π incl).fst _)).and
      ((a.fst _).widen_def (n := Prod.snd) y ((h.comp π incl).fst _))))).ex (BoundedDef.numbers H)

#print axioms wide_product
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
