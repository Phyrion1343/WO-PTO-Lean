import OneYTruth.Gap.NamePlace

/-! Pure formulas with a fixed syntax in every old carrier.
The variable context carries no arbitrary constants. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode

structure Base where
  U : Type
  V : ℕ → U → U → Prop
  H : HeadData V

abbrev Obj (B : Base) := Old B.V
abbrev Var (X : Base → Type) := ∀ B, X B → Obj B
abbrev Ctx (X : Base → Type) := Set (Var X)
abbrev Pred (X : Base → Type) := ∀ B, X B → Prop
abbrev Arr (Y X : Base → Type) := ∀ B, Y B → X B
abbrev Extend (X : Base → Type) (B : Base) := X B × Obj B

variable {X Y Z : Base → Type}

def Term (Γ : Ctx X) (u : Var X) := u ∈ Γ

def up (Γ : Ctx X) : Ctx (Extend X) :=
  insert (fun _ z => z.2) (Set.range fun t : Γ => fun B z => t.val B z.1)

def Map (Δ : Ctx Y) (Γ : Ctx X) (π : Arr Y X) :=
  ∀ ⦃u⦄, Term Γ u → Term Δ (fun B y => u B (π B y))

def Def (Γ : Ctx X) (P : Pred X) :=
  ∃ p : Formula, Matrix false p ∧ ∃ e : ℕ → Var X,
    (∀ i, p.free false i → Term Γ (e i)) ∧
    ∀ B x, Sat (part B.V) p (fun i => e i B x) ↔ P B x

def GraphOf (Γ : Ctx X) (u : Var X) :=
  Def (up Γ) (fun B z => u B z.1 = z.2)

end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
