import OneYTruth.Gap.TestExtension

/-!
# Eliminating named tests from the well-ordering sentence

Each program atom is replaced by its pure formula in the transitive
head. The two arguments must be numbers. The extra variable for the
named ω is local to that atom and fresh for both arguments. The
translation is independent of the theory index and the model.
-/
namespace OmegaY.PTO.Gap.Thin.Eliminate
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function OneY.PairPTO.Calibration
open TestExtension (Original)
open NatPlus (wObj)

variable {U : Type} {V : ℕ → U → U → Prop} {p : Formula}
    {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}
    {exhaust : Bool} {i : ℕ} {H : HeadData V}

theorem restrict_free (j : ℕ) (m : p.firstOrder) (h : (restrict p).free false j) : p.free false j := by
  induction p with
  | eq | rel => exact h
  | neg _ ih => exact ih m h
  | and _ _ ih jh => exact Or.imp (ih m.1) (jh m.2) h
  | ex k _ ih =>
    simp only [restrict,tag,free,forall_const,true_and] at h
    exact ⟨fun _ => h.1,ih m (h.2.resolve_left (fun u => u.elim h.1 h.1))⟩
  | mem | exSet => exact m.elim

def test (b : BareRun.Binary) (x y : ℕ) : Formula :=
  let w := x+y+1
  .and (number x) (.and (number y) (.ex w (.and (tag 7 w) (restrict (b.form w x y)))))

theorem test_original (b : BareRun.Binary) (x y : ℕ) : Original (test b x y) :=
  ⟨.inr rfl,.inr rfl,.inr rfl,
    (TestExtension.inside_original (TestExtension.matrix (b.small (x+y+1) x y))).2⟩

theorem test_first (b : BareRun.Binary) (x y : ℕ) : (test b x y).firstOrder :=
  ⟨trivial,trivial,trivial,(inside_first (b.form (x+y+1) x y)).2⟩

theorem test_free (b : BareRun.Binary) (x y j : ℕ) (h : (test b x y).free false j) :
    j = x ∨ j = y := by
  have a := restrict_free (p := b.form (x+y+1) x y) j (b.small _ _ _).first
  have c := b.slots (x+y+1) x y j
  simp only [test,tag,number,free,forall_const,true_and] at h
  grind only

theorem read (H : HeadData V) (b : BareRun.Binary) (w x y : ℕ)
    (hw : σ w = H.omega) (hx : NatObj V (σ x)) (hy : NatObj V (σ y)) :
    (restrict (b.form w x y)).Real V D σ ζ ↔
      b.eval (part V) (wObj H) (OldInduction.old H ⟨σ x,hx⟩) (OldInduction.old H ⟨σ y,hy⟩) := by
  classical
  let τ : ℕ → Old V := fun j =>
    if h : V 9 (σ j) (σ j) then ⟨σ j,h⟩ else wObj H
  have eq (j : ℕ) (o : Old V) (e : σ j = o.val) : τ j = o := by
    have a : V 9 (σ j) (σ j) := e.symm ▸ o.property
    exact Subtype.ext (by simp only [τ,dif_pos a,e])
  have aw := eq w (wObj H) hw
  have ax := eq x (OldInduction.old H ⟨σ x,hx⟩) rfl
  have ay := eq y (OldInduction.old H ⟨σ y,hy⟩) rfl
  have m := (b.small w x y).first
  have h (j : ℕ) (f : (restrict (b.form w x y)).free false j) : σ j = (τ j).val := by
    rcases b.slots w x y j (restrict_free j m f) with rfl|rfl|rfl
    · rw [aw]; exact hw
    · rw [ax]; rfl
    · rw [ay]; rfl
  have a : (restrict (b.form w x y)).Real V D σ ζ ↔
      (restrict (b.form w x y)).Real V D (fun j => (τ j).val) ζ :=
    (Ren.identity _).transfer h (fun _ _ => rfl)
  rw [a,restrict_real (F := fun _ => True) (ξ := fun _ _ => False)
    (τ := τ) m (fun _ _ => rfl),b.read,aw,ax,ay]

theorem test_real (g : BareRun.Named H) (t x y : ℕ) :
    (test (BareRun.formula t) x y).Real V D σ ζ ↔ V (2*t+2) (σ x) (σ y) := by
  let w := x+y+1
  have body (hx : NatObj V (σ x)) (hy : NatObj V (σ y)) :
      (restrict ((BareRun.formula t).form w x y)).Real V D (update σ w H.omega) ζ ↔
        V (2*t+2) (σ x) (σ y) := by
    have a : x ≠ w := by unfold w; omega
    have b : y ≠ w := by unfold w; omega
    have hx' : NatObj V (update σ w H.omega x) := by rwa [update_of_ne a]
    have hy' : NatObj V (update σ w H.omega y) := by rwa [update_of_ne b]
    rw [read H _ _ _ _ (update_self _ _ _) hx' hy',g.ok]
    simp only [Tests,update_of_ne a,update_of_ne b]
  simp only [test,number,Real,tag,update_self]
  constructor
  · rintro ⟨hx,hy,z,e,h⟩
    obtain rfl := (H.nameOmega _).mp e
    exact (body hx hy).mp h
  · intro h
    obtain ⟨hx,hy⟩ := g.dom _ _ _ h
    exact ⟨hx,hy,H.omega,(H.nameOmega _).mpr rfl,(body hx hy).mpr h⟩

def atom (r x y : ℕ) : Formula :=
  if r = 0 ∨ r % 2 = 1 then .rel r x y else test (BareRun.formula ((r-2)/2)) x y

def translate : Formula → Formula
  | .rel r x y => atom r x y
  | .neg p => .neg (translate p)
  | .and p q => .and (translate p) (translate q)
  | .ex i p => .ex i (translate p)
  | .exSet i p => .exSet i (translate p)
  | p => p

theorem original (p : Formula) : Original (translate p) := by
  induction p with
  | rel r x y =>
    rw [translate,atom]
    split
    · assumption
    · exact test_original _ _ _
  | and _ _ ih jh => exact ⟨ih,jh⟩
  | neg _ ih | ex _ _ ih | exSet _ _ ih => exact ih
  | _ => exact trivial

theorem first (h : p.firstOrder) : (translate p).firstOrder := by
  induction p with
  | rel r x y =>
    rw [translate,atom]
    split
    · exact trivial
    · exact test_first _ _ _
  | and _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | neg _ ih | ex _ _ ih => exact ih h
  | _ => exact h

theorem free (j : ℕ) (h : (translate p).free false j) : p.free false j := by
  induction p with
  | rel r x y =>
    rw [translate,atom] at h
    split at h
    · exact h
    · exact ⟨rfl,test_free _ _ _ _ h⟩
  | and _ _ ih jh => exact Or.imp ih jh h
  | neg _ ih => exact ih h
  | ex _ _ ih | exSet _ _ ih => exact ⟨h.1,ih h.2⟩
  | _ => exact h

theorem real (g : BareRun.Named H) (p : Formula) :
    (translate p).Real V D σ ζ ↔ p.Real V D σ ζ := by
  induction p generalizing σ ζ with
  | rel r x y =>
    rw [translate,atom]
    split
    · exact Iff.rfl
    · rw [test_real g,show 2*((r-2)/2)+2 = r by omega]
      exact Iff.rfl
  | and _ _ ih jh => exact and_congr ih jh
  | neg _ ih => exact not_congr ih
  | ex _ _ ih => exact exists_congr fun _ => ih
  | exSet _ _ ih => exact exists_congr fun _ => and_congr Iff.rfl ih
  | _ => exact Iff.rfl

theorem valid (g : BareRun.Named H) (p : Formula) :
    Valid V D (translate p) ↔ Valid V D p :=
  ⟨fun h σ ζ hζ => (real g p).mp (h σ ζ hζ),fun h σ ζ hζ => (real g p).mpr (h σ ζ hζ)⟩

theorem valid_iff (M : Model exhaust i V)
    (names : ∀ t, Valid V (fun _ => True) (NamedTests.axiomFor t (BareRun.formula t)))
    (p : Formula) : Valid V D (translate p) ↔ Valid V D p := by
  apply valid (H := M.toHeadData)
  apply (Defined.named_iff _).mp
  rintro _ ⟨t,rfl⟩
  exact names t

/-- Derivability after removing every definition and every named atom. -/
theorem derives (p : Formula) :
    Derives (Readback.thin ∅) (Defined.axioms exhaust i) p ↔
      Derives (Readback.thin ∅) (theory exhaust i) (translate p) := by
  rw [← TestExtension.conservative (original p)]
  have agree {X : Type} [Nonempty X] {W : ℕ → X → X → Prop} {E : (X → Prop) → Prop}
      (non : ∃ A, E A) (hyp : ∀ q ∈ Defined.axioms exhaust i, Valid W E q) :
      Valid W E (translate p) ↔ Valid W E p := by
    obtain ⟨M,g⟩ := (Defined.models (exhaust := exhaust) (i := i) (V := W)).mp
      fun a ha => (Defined.pure_valid non (Defined.first ha)).mp (hyp _ ha)
    exact valid g _
  constructor
  · intro d
    apply complete
    intro X _ W E non base hyp
    exact (agree non hyp).mpr (sound d base hyp)
  · intro d
    apply complete
    intro X _ W E non base hyp
    exact (agree non hyp).mp (sound d base hyp)

/-- The target uses just the thin axioms. No arithmetic frame axioms remain. -/
theorem tr_iff (p : Formula) :
    Derives outer (Defined.axioms exhaust i) (tr p) ↔
      Derives (Readback.thin ∅) (theory exhaust i) (translate (tr p)) :=
  Defined.remove_core.trans (derives _)

/-- Change only the WO readout of the calculus. -/
def wo (c : Nat.Partrec.Code) : Formula := translate (tr (Descent.paperWO c))
def bare : Calculus Formula := calculus ∅ wo

theorem wo_original (c : Nat.Partrec.Code) : Original (wo c) := original _
theorem wo_first (c : Nat.Partrec.Code) : (wo c).firstOrder := first (tr_pure _)

theorem rules {Γ : Set Formula} :
    Derives (Readback.thin ∅) Γ p ↔ Derives bare Γ p := by
  unfold Readback.thin bare
  rw [Second.derives_iff,Second.derives_iff]

theorem proven_iff (P : Presentation) :
    Proven outer (Defined.axioms exhaust i) P ↔ Proven bare (theory exhaust i) P :=
  (tr_iff (Descent.paperWO P.index)).trans rules

theorem same_spectrum (exhaust : Bool) (i : ℕ) :
    spectrum outer (Defined.axioms exhaust i) = spectrum bare (theory exhaust i) := by
  ext α
  exact exists_congr fun P => and_congr (proven_iff P) Iff.rfl

theorem same_pto (exhaust : Bool) (i : ℕ) :
    woPTO outer (Defined.axioms exhaust i) = woPTO bare (theory exhaust i) :=
  congrArg sSup (same_spectrum exhaust i)

/-- Direct semantics of the eliminated tests, even when the original
model gives arbitrary values to positive even relation symbols. -/
def relation (H : HeadData V) (t : ℕ) (x y : Num V) :=
  (BareRun.formula t).eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y)

theorem tests_eq (H : HeadData V) : Tests (TestExtension.extend H) = relation H := by
  funext t x y
  rw [Tests,TestExtension.on_tests]
  exact propext ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨x.property,y.property,h⟩⟩

theorem expanded (M : Model exhaust i V) :
    ∃ N : Model exhaust i (TestExtension.extend M.toHeadData), BareRun.Named N.toHeadData := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N⟩ := model_iff.mp (TestExtension.preserved M)
  exact ⟨N,TestExtension.extension_named _ _⟩

theorem tr_valid (M : Model exhaust i V) (p : Formula) :
    Valid V (fun _ => True) (translate (tr p)) ↔
      Valid (relation M.toHeadData) (Reals V) p := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := expanded M
  rw [TestExtension.valid (TestExtension.agrees M.toHeadData) (original _),
    valid g,Reduct.valid_iff g.frame.non g.frame.sorts,tests_eq]
  rfl

theorem wo_valid (M : Model exhaust i V) (c : Nat.Partrec.Code) :
    Valid V (fun _ => True) (wo c) ↔
      IsStrictTotalOrder (Num V) (relation M.toHeadData (indexOf c)) ∧
      Induct (Reals V) (relation M.toHeadData (indexOf c)) := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨N,g⟩ := expanded M
  have m : ModelOf paBase (relation M.toHeadData) (Reals V) := by
    rw [← tests_eq]
    exact g.frame.aca
  letI : Nonempty (Num V) := g.frame.sorts.num
  rw [wo,tr_valid M]
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty (Num V)›
    obtain ⟨A,a⟩ := m.existsSet
    exact (Descent.paperWO_real m c).mp (h (fun _ => x) (fun _ => A) (fun _ => a))
  · exact fun h _ _ _ => (Descent.paperWO_real m c).mpr h

end OmegaY.PTO.Gap.Thin.Eliminate
