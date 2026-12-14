import OneYTruth.Gap.NameCopy

/-! Transport of the original head schemata under a membership
isomorphism. In particular replacement is transported for every
allowed pure formula, independently of other relation symbols. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct OneY.PairPTO.ACA.Second Formula Function

theorem matrix_head {p : Formula} (q : Head p) : Matrix false p := by
  cases q with
  | basic b =>
    cases b with
    | ext => exact Val.imp_matrix (Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.mem _ _))) (.eq _ _)
    | empty => exact Val.ex_matrix _ (Val.all_matrix _ (.neg (.mem _ _)))
    | pair => exact Val.ex_matrix _ (Val.all_matrix _ (Val.iff_matrix (.mem _ _)
        (Val.alt_matrix (.eq _ _) (.eq _ _))))
    | union => exact Val.ex_matrix _ (Val.all_matrix _ (Val.iff_matrix (.mem _ _)
        (Val.ex_matrix _ (.both (.mem _ _) (.mem _ _)))))
    | infinity => exact Val.ex_matrix _ (Parse.inductive_matrix _)
    | reg => exact Val.imp_matrix (Val.ex_matrix _ (.mem _ _)) (Val.ex_matrix _
        (.both (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.neg (.mem _ _))))))
    | sep m _ => exact Val.ex_matrix _ (Val.all_matrix _
        (Val.iff_matrix (.mem _ _) (.both (.mem _ _) m)))
  | replace m _ _ =>
    exact Val.imp_matrix (Val.all_matrix _ (Val.imp_matrix (.mem _ _)
      (Val.ex_matrix _ (Val.all_matrix _ (Val.iff_matrix m (.eq _ _))))))
      (Val.ex_matrix _ (Val.all_matrix _ (Val.iff_matrix (.mem _ _)
        (Val.ex_matrix _ (.both (.mem _ _) m)))))

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  (e : U ≃ W) (h : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))

include e h
theorem iso_head (v : Head.Model V) : Head.Model T := by
  apply Head.model_iff.mp
  intro p q σ ζ _
  have l : EdgeCode.Sat V p (e.symm ∘ σ) :=
    Head.model_iff.mpr v p q _ _ (fun _ => trivial)
  have r := (equivalent (matrix_head q) e h (e.symm ∘ σ)).mp l
  rw [← comp_assoc,Equiv.self_comp_symm,id_comp] at r
  exact (p.forget_real q.first T (fun _ => True) (fun _ => False) σ ζ).mpr
    ((p.forget_real q.first T (fun _ => True) (fun _ => False) σ (fun _ _ => False)).mp r)

theorem iso_vl (s : U) (v : Constructible Truth.checks V) : Constructible Truth.checks T := by
  have m : Matrix false (constructible Truth.checks) :=
    Val.all_matrix _ (Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _
      (.both (Levels.Syntax.history_matrix _) (.mem _ _)))))
  exact (constructible_real Truth.checks).mp
    ((equivalent m e h (fun _ => s)).mp ((constructible_real _).mpr v))

theorem iso_ac (s : U) (v : Graph.Choice V) : Graph.Choice T := by
  have m : Matrix false choiceAx := Val.all_matrix _ (Val.imp_matrix
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.ex_matrix _ (.mem _ _))))
    (Val.ex_matrix _ (.both (Val.onDomain_matrix _ _) (Val.all_matrix _
      (Val.all_matrix _ (Val.imp_matrix (Val.entry_matrix _ _ _) (.mem _ _)))))))
  exact choiceAx_real.mp ((equivalent m e h (fun _ => s)).mp (choiceAx_real.mpr v))

theorem iso_hc (v : Graph.HC V) (n : ∀ x, T 7 (e x) (e x) → V 7 x x) :
    Graph.HC T := by
  intro z hz a non
  obtain ⟨w,rfl⟩ := e.surjective z
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,m⟩ := non
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨g,t⟩ := v w (n w hz) x ⟨_,(h u x).mpr m⟩
  have b : Matrix false (surj 0 1 2) :=
    .both (Val.onDomain_matrix _ _) (Val.all_matrix _
      (Val.iff_matrix (.mem _ _) (Val.ex_matrix _ (Val.entry_matrix _ _ _))))
  let σ := fun i : ℕ => if i = 0 then g else if i = 1 then w else x
  exact ⟨_,(surj_real 0 1 2).mp ((equivalent b e h σ).mp ((surj_real 0 1 2).mpr t))⟩

#print axioms iso_head
#print axioms iso_hc
end OmegaY.PTO.Gap.Thin.HeadClock
