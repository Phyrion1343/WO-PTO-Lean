import OneYTruth.Gap.ScriptSolution
import OneYTruth.Gap.AuxClassCopy
import OneYTruth.Gap.HistBound

/-! A single class in the extended universe records the auxiliary row
on every finite vector of ground arguments, including off-clock keys. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term Obj Expr)
variable {K k r m : ℕ} {N R O X : Type} {B : Frame K r m N R O} {S : Signature K r m}
  {A : SetTree.Arithmetic B.test B.sets} {Γ : Ctx N R O X}

noncomputable def wrap : ∀ {k : ℕ}, (Fin k → Obj A) → Obj A → Obj A
  | 0,_,z => z
  | _+1,u,z => SetTree.pair (u 0) (wrap (Fin.tail u) z)

theorem wrap_inj {u v : Fin k → Obj A} {z w : Obj A} (e : wrap u z = wrap v w) :
    u = v ∧ z = w := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _,e⟩
  | succ k ih =>
    rw [wrap,wrap] at e
    obtain ⟨l,r⟩ := SetTree.Build.pair_split e
    obtain ⟨b,a⟩ := ih r
    exact ⟨funext fun i => Fin.cases l (fun j => congrFun b j) i,a⟩

theorem wrap_def {v : X → Fin k → Obj A} {z : X → Obj A}
    (a : ∀ i, Object Γ (fun x => v x i)) (b : Object Γ z) :
    Object Γ (fun x => wrap (v x) (z x)) := by
  induction k with
  | zero => exact b
  | succ k ih =>
    exact (a 0).pair (ih (v:=fun x => Fin.tail (v x)) (fun j => a j.succ))

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]

omit [Nonempty N] [Nonempty R] [LinearOrder O] in
theorem vecO {P : X → (Fin k → O) → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ u : Y → Fin k → O, (∀ j, Term Δ.ord (fun y => u y j)) →
        Def B Δ (fun y => P (π y) (u y))) :
    Def B Γ (fun x => ∃ v, P x v) := by
  induction k generalizing X with
  | zero =>
    have l : Map Γ Γ id := ⟨fun h => h,fun h => h,fun h => h⟩
    refine (p _ l (fun _ => Fin.elim0) (fun j => Fin.elim0 j)).congr ?_
    intro x
    exact ⟨fun h => ⟨_,h⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → O) ▸ h⟩
  | succ k ih =>
    suffices Def B Γ (fun x => ∃ z, ∃ v : Fin k → O, P x (Fin.cons z v)) by
      refine this.congr ?_
      intro x
      exact ⟨fun ⟨_,_,t⟩ => ⟨_,t⟩,
        fun ⟨v,t⟩ => ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩⟩
    apply exO
    intro Y Δ π a z h
    apply ih
    intro Z Θ ρ b v d
    refine p _ (a.trans b) (fun y => Fin.cons (z (ρ y)) (v y)) ?_
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact b.ord h
    | succ j => simp only [Fin.cons_succ]; exact d _

theorem vecZ (h : Good B S) {P : X → (Fin k → Obj A) → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ u : Y → Fin k → Obj A, (∀ j, Object Δ (fun y => u y j)) →
        Def B Δ (fun y => P (π y) (u y))) :
    Def B Γ (fun x => ∃ v, P x v) := by
  induction k generalizing X with
  | zero =>
    have l : Map Γ Γ id := ⟨fun h => h,fun h => h,fun h => h⟩
    refine (p _ l (fun _ => Fin.elim0) (fun j => Fin.elim0 j)).congr ?_
    intro x
    exact ⟨fun h => ⟨_,h⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → Obj A) ▸ h⟩
  | succ k ih =>
    suffices Def B Γ (fun x => ∃ z, ∃ v : Fin k → Obj A, P x (Fin.cons z v)) by
      refine this.congr ?_
      intro x
      exact ⟨fun ⟨_,_,t⟩ => ⟨_,t⟩,
        fun ⟨v,t⟩ => ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩⟩
    apply exObj h
    intro Y Δ π a z e
    apply ih
    intro Z Θ ρ b v d
    refine p _ (a.trans b) (fun y => Fin.cons (z (ρ y)) (v y)) ?_
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact e.comp (b.ground B)
    | succ j => simp only [Fin.cons_succ]; exact d _

omit [LinearOrder O] in
theorem everyDef {I : Type} [Fintype I] {P : I → X → Prop} (a : ∀ i, Def B Γ (P i)) :
    Def B Γ (fun x => ∀ i, P i x) := by
  classical
  have f := Tower.someFin (B:=B) (Γ:=Γ) (Q:=fun x i => ¬P i x)
    (Set.finite_univ (α:=I)) (fun i _ => (a i).neg)
  exact f.neg.congr fun _ => by simp

variable {C : Frame K 2 1 N R O} {D : SetTree.Arithmetic C.test C.sets}
  {q : Form K}

theorem joint_class (g : Good C (laws q)) (d : O) :
    ∃ y : Tower.U C D, ∀ (u : Keys K (Obj D)) z,
    Tower.mem (.inl (wrap u z)) y ↔
      Joint.row C d (toLex (Ranking.rank g (first q) d ∘ u)) z := by
  let rank := Ranking.rank (A:=D) g (first q) d
  let P := fun w : Obj D => ∃ u : Keys K (Obj D), ∃ z,
    wrap u z = w ∧ ∃ v : Keys K O, (∀ i, rank (u i) = v i) ∧ Joint.row C d (toLex v) z
  have f : Class (B:=C) P := by
    intro X Γ w a
    unfold P comp
    apply vecZ g
    intro Y Δ π t u b
    apply exObj g
    intro Z Θ σ l z c
    have j := wrap_def (v:=u ∘ σ) (fun i => (b i).comp (l.ground C)) c
    refine (arithmetic g (j.eq (a.comp ((t.trans l).ground C)))).and ?_
    apply vecO
    intro T Φ τ m v e
    refine Def.and (everyDef ?_) (row_def (u:=fun x => toLex (v x)) g e (Term.const d)
      (c.comp (m.ground C)))
    intro i
    exact Ranking.graph g (first q) ((b i).comp ((l.trans m).ground C)) (e i) (Term.const d)
  obtain ⟨y,h⟩ := Tower.classObj f
  refine ⟨y,fun u z => (h _).trans ?_⟩
  constructor
  · rintro ⟨w,⟨s,t,a,v,e,r⟩,b⟩
    obtain ⟨rfl,rfl⟩ := wrap_inj (a.trans (Sum.inl.inj b).symm)
    have d : rank ∘ s = v := funext e
    rwa [← d] at r
  intro r
  exact ⟨_,⟨u,z,rfl,rank ∘ u,fun _ => rfl,r⟩,rfl⟩

#print axioms joint_class
end OmegaY.PTO.Gap.Aux.Script
