import OneYTruth.Gap.BareRun

/-!
# First-order definitions for the named tests

The sort restriction is imposed in the ambient universe. Agreement
with the pure program formula is imposed inside the transitive head,
where the named ω and every number are available. We use the usual
universal reading of free object variables in the axioms.
-/
namespace OmegaY.PTO.Gap.Thin.NamedTests
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function

variable {U : Type} {V : ℕ → U → U → Prop}

def typed (t : ℕ) : Formula :=
  .imp (.rel (2*t+2) 0 1) (.and (number 0) (number 1))

def agree (t : ℕ) (p : BareRun.Binary) : Formula :=
  .imp (.and (tag 7 2) (.and (number 0) (number 1)))
    (iffF (p.form 2 0 1) (.rel (2*t+2) 0 1))

def axiomFor (t : ℕ) (p : BareRun.Binary) : Formula :=
  .and (typed t) (inside (agree t p))

theorem agree_first (t : ℕ) (p : BareRun.Binary) : (agree t p).firstOrder := by
  simp only [agree,Formula.imp,tag,number,iffF,firstOrder,(p.small 2 0 1).first,
    and_self]

theorem first (t : ℕ) (p : BareRun.Binary) : (axiomFor t p).firstOrder :=
  ⟨⟨trivial,trivial,trivial⟩,inside_first _⟩

theorem typed_iff (t : ℕ) : Valid V (fun _ => True) (typed t) ↔
    ∀ x y, V (2*t+2) x y → NatObj V x ∧ NatObj V y := by
  constructor
  · intro h x y
    have e := h (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simpa (disch := decide) only [typed,real_imp,Real,number,NatObj,update_self,
      update_of_ne] using e
  · intro h σ ζ _
    rw [typed,real_imp]
    exact h (σ 0) (σ 1)

theorem agree_iff (H : HeadData V) (t : ℕ) (p : BareRun.Binary) :
    Valid (part V) (fun _ => True) (agree t p) ↔
      ∀ x y : Num V, p.eval (part V) (NatPlus.wObj H)
        (OldInduction.old H x) (OldInduction.old H y) ↔ Tests V t x y := by
  constructor
  · intro h x y
    let σ := update (update (fun _ : ℕ => NatPlus.wObj H) 0 (OldInduction.old H x))
      1 (OldInduction.old H y)
    have e := h σ (fun _ _ => False) (fun _ => trivial)
    simp (disch := decide) only [agree,real_imp,real_iffF,p.read,Real,number,tag,σ,
      update_self,update_of_ne] at e
    exact e ⟨(H.nameOmega _).mpr rfl,x.property,y.property⟩
  · intro h σ ζ _
    rw [agree,real_imp,real_iffF,p.read]
    rintro ⟨hw,hx,hy⟩
    have ew : σ 2 = NatPlus.wObj H := Subtype.ext ((H.nameOmega _).mp hw)
    rw [ew]
    exact h ⟨(σ 0).val,hx⟩ ⟨(σ 1).val,hy⟩

theorem valid_iff (H : HeadData V) (t : ℕ) (p : BareRun.Binary) :
    Valid V (fun _ => True) (axiomFor t p) ↔
      (∀ x y, V (2*t+2) x y → NatObj V x ∧ NatObj V y) ∧
      (∀ x y : Num V, p.eval (part V) (NatPlus.wObj H)
        (OldInduction.old H x) (OldInduction.old H y) ↔ Tests V t x y) := by
  rw [← typed_iff,← agree_iff,← inside_iff (agree_first t p) ⟨NatPlus.wObj H⟩]
  exact ⟨fun h => ⟨fun σ ζ e => (h σ ζ e).1,fun σ ζ e => (h σ ζ e).2⟩,
    fun ⟨a,b⟩ σ ζ e => ⟨a σ ζ e,b σ ζ e⟩⟩

end OmegaY.PTO.Gap.Thin.NamedTests
