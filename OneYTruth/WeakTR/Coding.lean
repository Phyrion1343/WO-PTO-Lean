import OneYTruth.WeakTR.Comparison

/-! Pair coding of classes, including nonstandard natural indices. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable {b : Bool} {U V : R}

theorem Model.real_congr (s : Model b B) (E : O) (i : N) (h : B.read U = B.read V) :
    atStage B E i U ↔ atStage B E i V := by
  let v : Val N R O := ⟨fun _ => i, update (fun _ => U) 1 V, fun _ => E⟩
  have a : B.holds v (sameReal 0 1) := by
    simp [sameReal,Frame.holds,v]
    exact fun n => Iff.of_eq (congrFun h n)
  have t := (F.holds_iff _ _ _ _).mp (s.sat _ (Ax.ext 0 0 0 1 0) v ((s.eq _ _).mpr rfl) a)
  simpa [v] using t

abbrev Numbers (B : Structure N R O) := SetTree.Arithmetic B.test B.sets

theorem before_iff (A : Numbers B) (L : R) (i j : N) :
    before B L i j ↔ B.mem (A.raw.pair i j) L := by
  constructor
  · rintro ⟨k,f,g,t⟩
    rw [(A.raw.fst_graph _ _).mp f,(A.raw.snd_graph _ _).mp g,A.raw.pair_unpair]
    exact t
  exact fun h => ⟨_,(A.raw.fst_graph _ _).mpr (A.raw.left_pair _ _).symm,
    (A.raw.snd_graph _ _).mpr (A.raw.right_pair _ _).symm,h⟩

def Binary (B : Structure N R O) (p : N → N → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} (i j : X → N), Term Γ.num i → Term Γ.num j →
    Defined B Γ (fun x => p (i x) (j x))

def RealRel (B : Structure N R O) (p : R → R → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} (i j : X → R), Term Γ.real i → Term Γ.real j →
    Defined B Γ (fun x => p (i x) (j x))

variable [Nonempty N] [Nonempty R] [Nonempty O]

theorem encode (s : Model b B) (A : Numbers B) {p : N → N → Prop} (d : Binary B p) :
    ∃ L, ∀ i j, before B L i j ↔ p i j := by
  have defn : Defined B (one N R O) (fun k => ∃ i j,
      B.test Raw.fstIndex k i ∧ B.test Raw.sndIndex k j ∧ p i j) := by
    apply Defined.exN
    intro X Γ π f i u
    apply Defined.exN
    intro Y Δ ρ g j v
    have t := (f.trans g).num (a:=id) (.inl rfl)
    exact (Defined.test _ t (g.num u)).and ((Defined.test _ t v).and (d _ _ (g.num u) v))
  obtain ⟨L,h⟩ := defn.close s
  refine ⟨L,fun i j => ?_⟩
  rw [before_iff A]
  change B.read L _ ↔ _
  simp [h,A.raw.fst_graph,A.raw.snd_graph,A.raw.left_pair,A.raw.right_pair]

omit [Nonempty O] in
theorem RealRel.left {p : R → R → Prop} (d : RealRel B p) (s : Model b B)
    (h : B.read U = B.read V) (W : R) : p U W ↔ p V W := by
  obtain ⟨E,t⟩ := Defined.collect (p:=fun _ X => p X W)
    (d _ _ (.inl rfl) (Term.const W)) s
  let c := Classical.arbitrary N
  rw [← t c U,← t c V,s.real_congr E c h]

omit [Nonempty O] in
theorem RealRel.right {p : R → R → Prop} (d : RealRel B p) (s : Model b B)
    (h : B.read U = B.read V) (W : R) : p W U ↔ p W V := by
  obtain ⟨E,t⟩ := Defined.collect (p:=fun _ X => p W X)
    (d _ _ (Term.const W) (.inl rfl)) s
  let c := Classical.arbitrary N
  rw [← t c U,← t c V,s.real_congr E c h]

omit [Nonempty R] [Nonempty O] in
theorem numInd (s : Model b B) (A : Numbers B) {p : N → Prop}
    (d : Defined B (one N R O) p) (z : p A.raw.zero)
    (step : ∀ i, p i → p (A.raw.S i)) : ∀ i, p i := by
  refine A.nat_induct p (d.close s) ?_
  intro i h
  rcases A.pred i with rfl|⟨j,rfl⟩
  · exact z
  exact step j (h j (A.lt_succ _))

#print axioms encode
#print axioms RealRel.left

end OneY.WeakTR.Source
