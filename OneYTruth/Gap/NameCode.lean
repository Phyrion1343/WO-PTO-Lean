import OneYTruth.Gap.OldSort

/-! An address and a payload form the internal name alphabet. All
components, including the finite counter of the address, are genuine
objects in the head. Tags are encoded by nested ordered pairs. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameCode
open Reduct Function OldDef
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
  {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}


noncomputable def pair (H : HeadData V) (a b : Old V) :=
  (Image.pair H.model a b).choose

theorem pair_spec (H : HeadData V) (a b : Old V) :
    Graph.Pair (part V) (pair H a b) a b := (Image.pair H.model a b).choose_spec

theorem pair_eq {a b c : Old V} :
    pair H a b = c ↔ Graph.Pair (part V) c a b :=
  ⟨fun h => h ▸ pair_spec H a b,fun h => Image.pair_unique H.model (pair_spec _ _ _) h⟩

theorem pair_inj {a b c d : Old V} (h : pair H a b = pair H c d) :
    a = c ∧ b = d := ((pair_eq.mp h).injective (pair_spec H _ _))

noncomputable def nest (H : HeadData V) :
    ∀ {n : ℕ}, (Fin n → O H) → Old V → Old V
  | 0,_,a => a
  | _+1,t,a => pair H (obj H (t 0)) (nest H (Fin.tail t) a)

theorem nest_inj {n} {t u : Fin n → O H} {a b : Old V} (h : nest H t a = nest H u b) :
    t = u ∧ a = b := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,h⟩
  | succ n ih =>
    rw [nest,nest] at h
    obtain ⟨f,l⟩ := pair_inj h
    obtain ⟨m,rfl⟩ := ih l
    exact ⟨funext fun i => Fin.cases (obj_inj H f) (fun j => congrFun m j) i,rfl⟩

abbrev Symbol (H : HeadData V) (k : ℕ) := Index H k × Old V

noncomputable def pack (H : HeadData V) (x : Symbol H k) :=
  pair H (obj H (cast H (ofLex x.1).1)) (nest H (ofLex (ofLex x.1).2) x.2)

theorem pack_inj (H : HeadData V) (k : ℕ) : Injective (pack (k:=k) H) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨f,l⟩ := pair_inj h
  obtain ⟨u,t⟩ := nest_inj l
  exact Prod.ext (ofLex.injective (Prod.ext (Subtype.ext (congrArg (fun x : Old V => x.val) f))
    (ofLex.injective u))) t

abbrev Ix (k : ℕ) (B : Base) : Type := Index B.H k
abbrev Sym (k : ℕ) (B : Base) := Symbol B.H k

structure Stage (Γ : Ctx X) (i : Arr X (Ix k)) : Prop where
  first : Term Γ (fun B x => num B (ofLex (i B x)).1)
  rest : ∀ j, Term Γ (fun B x => ordObj B (ofLex (ofLex (i B x)).2 j))

structure Letter (Γ : Ctx X) (s : Arr X (Sym k)) : Prop where
  time : Stage Γ (fun B x => (s B x).1)
  data : Term Γ (fun B x => (s B x).2)

variable {i j : Arr X (Ix k)} {s : Arr X (Sym k)} {f g h : Var X}

theorem Stage.comp (a : Stage Γ i) (l : Map Δ Γ π) : Stage Δ (fun B y => i B (π B y)) :=
  ⟨l a.first,fun _ => l (a.rest _)⟩

theorem Letter.comp (a : Letter Γ s) (l : Map Δ Γ π) : Letter Δ (fun B y => s B (π B y)) :=
  ⟨a.time.comp l,l a.data⟩

theorem Stage.lt (a : Stage Γ i) (b : Stage Γ j) :
    Def Γ (fun B x => i B x < j B x) := by
  have d (z : Fin (k+1)) : Def Γ (fun B x => (∀ l : Fin (k+1), l < z →
      ordObj B (ofLex (ofLex (i B x)).2 l) = ordObj B (ofLex (ofLex (j B x)).2 l)) ∧
      ofLex (ofLex (i B x)).2 z < ofLex (ofLex (j B x)).2 z) := by
    apply Def.and _ (Def.mem (a.rest z) (b.rest z))
    refine Def.finite fun l => ?_
    by_cases e : l < z
    · exact (Def.eq (a.rest l) (b.rest l)).congr fun _ _ => by simp [e]
    exact (Def.top Γ).congr fun _ _ => by simp [e]
  refine ((Def.mem a.first b.first).or ((Def.eq a.first b.first).and (Def.any d))).congr ?_
  intro B x
  letI := Canonical.numOrder B.H
  rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr
    ⟨fun e => Subtype.ext (congrArg (fun x : Old B.V => x.val) e),fun e => congrArg (num B) e⟩
    (exists_congr fun z => and_congr (forall_congr' fun l => imp_congr_right fun _ =>
      (obj_inj B.H).eq_iff) Iff.rfl))

theorem Stage.eq (a : Stage Γ i) (b : Stage Γ j) :
    Def Γ (fun B x => i B x = j B x) :=
  ((a.lt b).or (b.lt a)).neg.congr fun _ _ => by simp [le_antisymm_iff]

theorem pair_graph (a : GraphOf Γ f) (b : GraphOf Γ g) :
    GraphOf Γ (fun B x => pair B.H (f B x) (g B x)) := by
  refine a.fst.bind (R:=fun B z y => pair B.H y (g B z.1) = z.2) ?_
  intro Y Δ π l u h
  refine (b.fst.comp l).bind (R:=fun B y z => pair B.H (u B y) z = (π B y).2) ?_
  intro Z Θ ρ m v e
  exact (Def.pair (m (l (Term.snd Γ))) (m h) e).congr fun _ _ => pair_eq.symm

theorem nest_graph {n} {t : ∀ B, X B → Fin n → O B.H}
    (d : ∀ j, Term Γ (fun B x => obj B.H (t B x j))) (a : GraphOf Γ f) :
    GraphOf Γ (fun B x => nest B.H (t B x) (f B x)) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    simp only [nest]
    exact pair_graph (d 0).graph (ih (t:=fun B x => Fin.tail (t B x)) (fun j => d j.succ))

theorem Letter.graph (a : Letter Γ s) :
    GraphOf Γ (fun B x => pack B.H (s B x)) :=
  pair_graph a.time.first.graph
    (nest_graph (t:=fun B x => ofLex (ofLex (s B x).1).2) a.time.rest a.data.graph)

theorem existsVec {R : ∀ B, X B → (Fin k → O B.H) → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : ∀ B, Y B → Fin k → O B.H,
        (∀ j, Term Δ (fun B y => obj B.H (v B y j))) →
        Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => ∃ v, R B x v) := by
  induction k generalizing X with
  | zero =>
    have l : Map Γ Γ (fun _ => id) := fun {_} t => t
    refine (h _ l (fun _ _ => Fin.elim0) (fun j => Fin.elim0 j)).congr ?_
    intro B x
    exact ⟨fun t => ⟨_,t⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → O B.H) ▸ h⟩
  | succ k ih =>
    suffices Def Γ (fun B x => ∃ z, ∃ v : Fin k → O B.H, R B x (Fin.cons z v)) by
      refine this.congr ?_
      intro B x
      exact ⟨fun ⟨z,v,h⟩ => ⟨_,h⟩,
        fun ⟨v,t⟩ => ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩⟩
    apply Def.exOrd
    intro Y Δ π p z a
    apply ih
    intro Z Θ ρ q v d
    refine h _ (p.trans q) (fun B x => Fin.cons (z B (ρ B x)) (v B x)) ?_
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact q a
    | succ j => simp only [Fin.cons_succ]; exact d j

theorem exIndex {R : ∀ B, X B → Ix k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (Ix k), Stage Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => ∃ v, R B x v) := by
  suffices Def Γ (fun B x => ∃ a : Number B, ∃ v : Fin (k+1) → O B.H, R B x (toLex (a,toLex v))) by
    exact this.congr fun _ _ => ⟨fun ⟨_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ => ⟨(ofLex i).1,ofLex (ofLex i).2,t⟩⟩
  apply Def.exNum
  intro Y Δ π p z a
  apply existsVec
  intro Z Θ ρ q v d
  exact h _ (p.trans q) (fun B x => toLex (z B (ρ B x),toLex (v B x))) ⟨q a,d⟩

theorem exLetter {R : ∀ B, X B → Sym k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (Sym k), Letter Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => ∃ v, R B x v) := by
  suffices Def Γ (fun B x => ∃ a b, R B x (a,b)) by
    exact this.congr fun _ _ => by simp
  apply exIndex
  intro Y Δ π p i d
  apply Def.exObj
  intro Z Θ ρ q v e
  exact h _ (p.trans q) (fun B x => (i B (ρ B x),v B x)) ⟨d.comp q,e⟩

#print axioms exLetter
end OmegaY.PTO.Gap.Thin.HeadClock.NameCode
