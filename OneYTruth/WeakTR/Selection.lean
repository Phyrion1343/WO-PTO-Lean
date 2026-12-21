import OneYTruth.WeakTR.Restriction

/-! A section well-ordering the reals. All uniqueness statements are extensional. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

def Joined (B : Structure N R O) (U V W : R) :=
  ∀ k, B.mem k W ↔ ∃ i, B.test Raw.fstIndex k i ∧
    ((B.test Raw.sndIndex k i ∧ B.mem i U) ∨
      ∃ j, B.test Raw.succIndex i j ∧ B.test Raw.sndIndex k j ∧ B.mem i V)

def Pre (B : Structure N R O) (G : O) (c : N) (U V : R) :=
  ∃ W, Joined B U V W ∧ atStage B G c W

structure Selector (B : Structure N R O) (G : O) (c : N) : Prop where
  ir : ∀ U, ¬Pre B G c U U
  total : ∀ U V, (∀ i, B.mem i U ↔ B.mem i V) ∨ Pre B G c U V ∨ Pre B G c V U
  trans : ∀ U V W, Pre B G c U V → Pre B G c V W → Pre B G c U W
  least : ∀ E, (∃ U, atStage B E c U) →
    ∃ U, atStage B E c U ∧ ∀ V, atStage B E c V → ¬Pre B G c V U

theorem read_pre (B : Structure N R O) (v : Val N R O) (i j : ℕ) (u : i ≠ 3) (w : j ≠ 3) :
    B.holds v (precedes i j) ↔ Pre B (v.ord 0) (v.num 0) (v.real i) (v.real j) := by
  simp [precedes,joinReal,Pre,Joined,Frame.holds,F.either_real,u,w]

theorem read_global (B : Structure N R O) (v : Val N R O) :
    B.holds v globalOrder ↔ ∃ c G, Selector B G c := by
  simp only [globalOrder,F.ex_num,F.ex_ord,F.holds_both]
  refine exists_congr fun c => exists_congr fun G => ?_
  simp [realLinear,realFounded,Frame.holds,F.either_real,read_pre,sameReal]
  exact ⟨fun ⟨l,r⟩ => ⟨fun U => (l U).1,fun U V => ((l U).2 V).1,
    fun U V => ((l U).2 V).2,fun E k => k.elim (r E)⟩,fun h => ⟨fun U => ⟨h.ir U,
    fun V => ⟨h.total U V,h.trans U V⟩⟩,fun E X t => h.least E ⟨X,t⟩⟩⟩

variable [Nonempty N] [Nonempty R] {G : O} {c : N} {p : R → Prop}

theorem Model.selector [Nonempty O] (s : Model true B) : ∃ c G, Selector B G c := by
  let v : Val N R O :=
    ⟨fun _ => Classical.arbitrary N,fun _ => Classical.arbitrary R,fun _ => Classical.arbitrary O⟩
  exact (read_global B v).mp (s.sat _ (Ax.global rfl) v)

def First (B : Structure N R O) (G : O) (c : N) (p : R → Prop) (U : R) :=
  p U ∧ ∀ V, p V → ¬Pre B G c V U

theorem Selector.select {b : Bool} (h : Selector B G c) (s : Model b B)
    (d : Defined B (two N R O) (fun x => p x.2)) (e : ∃ U, p U) :
    ∃ U, First B G c p U := by
  obtain ⟨E,f⟩ := Defined.collect (p:=fun _ => p) d s
  obtain ⟨U,t⟩ := e
  obtain ⟨W,a,v⟩ := h.least E ⟨U,(f c U).mpr t⟩
  exact ⟨W,(f c W).mp a,fun V u => v V ((f c V).mpr u)⟩

omit [Nonempty N] [Nonempty R] in
theorem Selector.unique (h : Selector B G c) {U V : R}
    (a : First B G c p U) (b : First B G c p V) : B.read U = B.read V := by
  have t := ((h.total U V).resolve_right (not_or.mpr ⟨b.2 U a.1,a.2 V b.1⟩))
  exact funext fun i => propext (t i)

#print axioms Model.selector
#print axioms Selector.select

end OneY.WeakTR.Source
