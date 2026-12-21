import OneYTruth.WeakTR.Combine

/-! Definability with only explicitly listed predicates. There are no implicit class constants. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

inductive Expr (B : Structure N R O) :
    {X : Type} → Ctx N R (Cl N R) X → (X → Prop) → Prop where
  | bot {X : Type} {U : Ctx N R (Cl N R) X} : Expr B U (fun _ => False)
  | eq {X : Type} {U : Ctx N R (Cl N R) X} {i j : X → N} : Term U.num i → Term U.num j → Expr B U (fun x => i x = j x)
  | test {X : Type} {U : Ctx N R (Cl N R) X} (t : ℕ) {i j : X → N} :
    Term U.num i → Term U.num j → Expr B U (fun x => B.test t (i x) (j x))
  | bit {X : Type} {U : Ctx N R (Cl N R) X} {i : X → N} {r : X → R} :
    Term U.num i → Term U.real r → Expr B U (fun x => B.mem (i x) (r x))
  | call {X : Type} {U : Ctx N R (Cl N R) X} {H : X → Cl N R} {i : X → N} {r : X → R} :
    H ∈ U.ord → Term U.num i → Term U.real r → Expr B U (fun x => H x (i x) (r x))
  | arrow {X : Type} {U : Ctx N R (Cl N R) X} {P Q : X → Prop} : Expr B U P → Expr B U Q → Expr B U (fun x => P x → Q x)
  | num {X : Type} {U : Ctx N R (Cl N R) X} {p : X → N → Prop} :
    Expr B U.n (fun x => p x.1 x.2) → Expr B U (fun x => ∀ i, p x i)
  | real {X : Type} {U : Ctx N R (Cl N R) X} {p : X → R → Prop} :
    Expr B U.s (fun x => p x.1 x.2) → Expr B U (fun x => ∀ r, p x r)

def Sub (T : Ctx N R (Cl N R) Y) (U : Ctx N R (Cl N R) X) (π : Y → X) :=
  Map T U π ∧ ∀ {H}, H ∈ U.ord → H ∘ π ∈ T.ord

theorem Sub.trans (f : Sub T U π) (g : Sub S T ρ) : Sub S U (π ∘ ρ) :=
  ⟨f.1.trans g.1,fun t => g.2 (f.2 t)⟩
theorem Sub.self (U : Ctx N R (Cl N R) X) : Sub U U id :=
  ⟨⟨fun t => t, fun t => t, fun t => t⟩,fun t => t⟩
theorem Sub.n (U : Ctx N R (Cl N R) X) : Sub U.n U Prod.fst :=
  ⟨Map.n _,fun {H} h => ⟨⟨H,h⟩,rfl⟩⟩
theorem Sub.s (U : Ctx N R (Cl N R) X) : Sub U.s U Prod.fst :=
  ⟨Map.s _,fun {H} h => ⟨⟨H,h⟩,rfl⟩⟩

namespace Expr
theorem congr (d : Expr B U P) (e : ∀ x, P x ↔ Q x) : Expr B U Q :=
  (funext fun x => propext (e x) : P = Q) ▸ d
theorem neg (d : Expr B U P) : Expr B U (fun x => ¬P x) := .arrow d .bot
theorem and (d : Expr B U P) (e : Expr B U Q) : Expr B U (fun x => P x ∧ Q x) :=
  (d.arrow e.neg).neg.congr fun _ => by tauto
theorem or (d : Expr B U P) (e : Expr B U Q) : Expr B U (fun x => P x ∨ Q x) :=
  (d.neg.arrow e).congr fun _ => by tauto
theorem iff (d : Expr B U P) (e : Expr B U Q) : Expr B U (fun x => P x ↔ Q x) :=
  ((d.arrow e).and (e.arrow d)).congr fun _ => iff_iff_implies_and_implies.symm
theorem ex {p : X → N → Prop} (d : Expr B U.n (fun x => p x.1 x.2)) :
    Expr B U (fun x => ∃ i, p x i) :=
  (Expr.num (p:=fun x i => ¬p x i) d.neg).neg.congr fun _ => by simp
theorem exN {p : X → N → Prop}
    (h : ∀ {Y : Type} {T : Ctx N R (Cl N R) Y} (π : Y → X), Sub T U π →
      ∀ i, Term T.num i → Expr B T (fun y => p (π y) (i y))) :
    Expr B U (fun x => ∃ i, p x i) :=
  Expr.ex (h _ (Sub.n _) Prod.snd (.inl (.inl rfl)))
end Expr

/-- A predicate macro may be used under further number and real binders. -/
def Visible (B : Structure N R O) (U : Ctx N R (Cl N R) X) (H : X → Cl N R) :=
  ∀ {Y : Type} {T : Ctx N R (Cl N R) Y} (π : Y → X), Sub T U π →
    ∀ i r, Term T.num i → Term T.real r → Expr B T (fun y => H (π y) (i y) (r y))

theorem Visible.weaken (h : Visible B U H) (f : Sub T U π) : Visible B T (H ∘ π) :=
  fun _ g => h _ (f.trans g)
theorem Visible.var (a : H ∈ U.ord) : Visible B U H :=
  fun _ f _ _ i r => Expr.call (f.2 a) i r
theorem Visible.use (h : Visible B U H) {i r} (a : Term U.num i) (b : Term U.real r) :
    Expr B U (fun x => H x (i x) (r x)) := h _ (Sub.self _) _ _ a b

def Op (B : Structure N R O) (p : Rule N R) :=
  ∀ {X : Type} {U : Ctx N R (Cl N R) X} {H}, Visible B U H → Visible B U (p ∘ H)

def Op₂ (B : Structure N R O) (q : Param N R) :=
  ∀ {X : Type} {U : Ctx N R (Cl N R) X} {G H},
    Visible B U G → Visible B U H → Visible B U (fun x => q (G x) (H x))

theorem Op.id : Op B id := fun u => u
theorem Op.comp (a : Op B p) (b : Op B q) : Op B (p ∘ q) := fun u => a (b u)

#print axioms Expr.exN
#print axioms Op.comp
end Flat

end OneY.WeakTR.Source
