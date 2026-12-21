import OneYTruth.WeakTR.OpenFormula

/-! Finite declaration parameters can be eliminated without a uniform solution over input codes. -/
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

variable {E F : Cl N R} {I : Index B}

theorem Expr.tag (A : Numbers B) (c : N) {i j : X → N} (u : Term U.num i)
    (v : Term U.num j) : Expr B U (fun x => Tag A c (i x) = j x) := by
  refine ((Expr.test Raw.fstIndex v (Term.const c)).and
    (Expr.test Raw.sndIndex v u)).congr fun x => ?_
  rw [A.raw.fst_graph,A.raw.snd_graph]
  constructor
  · rintro ⟨h,t⟩
    rw [Tag,h,t,A.raw.pair_unpair]
  intro e
  rw [← e,Tag,A.raw.left_pair,A.raw.right_pair]
  exact ⟨rfl,rfl⟩

theorem Op.tag (A : Numbers B) (c : N) : Op B (pull (Tag A c)) := by
  intro X U H h Y T π f i r a u
  have d : Expr B T (fun y => ∃ j, Tag A c (i y) = j ∧ H (π y) j (r y)) := by
    apply Expr.exN
    intro Z S ρ g j b
    exact (Expr.tag A c (g.1.num a) b).and (h _ (f.trans g) j _ b (g.1.real u))
  exact d.congr fun _ => by simp [pull]

theorem Op.combine (A : Numbers B) (c d : N) (a : Op B p)
    {q : Param N R} (b : Op₂ B q) : Op B (Flat.combine (Tag A c) (Tag A d) p q) := by
  intro X U H h Y T π f k r u t
  have l : Visible B U (pull (Tag A c) ∘ H) := Op.tag A c h
  have g : Visible B U (pull (Tag A d) ∘ H) := Op.tag A d h
  simp only [Function.comp_apply, Flat.combine]
  refine Expr.or (Expr.exN ?_) (Expr.exN ?_)
  · intro Z S ρ e i v
    exact (Expr.tag A c v (e.1.num u)).and (a l _ (f.trans e) _ _ v (e.1.real t))
  intro Z S ρ e i v
  exact (Expr.tag A d v (e.1.num u)).and (b l g _ (f.trans e) _ _ v (e.1.real t))

def Seal (B : Structure N R O) (E : Cl N R) :=
  (∃ Z, atStage B Z = E) ∧ ∃ (I : Index B) (p : Rule N R), Op B p ∧ Solves I p E

def From (B : Structure N R O) (F E : Cl N R) := ∃ p, Op B p ∧ p F = E

def Closed (B : Structure N R O) (E : Cl N R) := ∃ F, Seal B F ∧ From B F E

theorem From.self (E : Cl N R) : From B E E := ⟨id,Op.id,rfl⟩
theorem From.trans {G : Cl N R} (a : From B E F) (b : From B F G) : From B E G := by
  obtain ⟨q,h,rfl⟩ := b
  obtain ⟨p,l,rfl⟩ := a
  exact ⟨_,h.comp l,rfl⟩

def CtxOf (N R X : Type) (n : Set (X → N)) (r : Set (X → R))
    (Z : Set (Cl N R)) : Ctx N R (Cl N R) X :=
  ⟨n,r,{f | ∃ H ∈ Z, f = fun _ => H}⟩

/-- An externally fixed declaration per order and body.
No predicate selecting solutions as the inputs vary. -/
structure Basis (B : Structure N R O) : Prop where
  eq : ∀ i j, B.eqN i j ↔ i = j
  arith : Nonempty (Numbers B)
  separate : ∀ P, Expr B (CtxOf N R N {id} ∅ (Seal B)) P → B.sets P
  solve : ∀ I : Index B, ∀ p, Op B p → ∃ Z, Solves I p (atStage B Z)

theorem Seal.visible (h : Seal B E) {n r} :
    Visible B (CtxOf N R X n r (Seal B)) (fun _ => E) := by
  apply Visible.var
  exact ⟨E,h,rfl⟩

theorem Closed.visible (h : Closed B E) {n r} :
    Visible B (CtxOf N R X n r (Seal B)) (fun _ => E) := by
  obtain ⟨F,u,p,q,rfl⟩ := h
  apply q (H:=fun _ => F)
  exact u.visible

theorem Closed.difference (a : Closed B E) (b : Closed B F) (h : Basis B) :
    B.sets (fun i => ¬∀ U, E i U ↔ F i U) := by
  let V := CtxOf N R N {id} ∅ (Seal B)
  have u : Term V.num id := .inl rfl
  have v : Term V.s.real Prod.snd := .inl (.inl rfl)
  apply h.separate
  refine Expr.neg (Expr.real ?_)
  exact (a.visible _ (Sub.s V) _ _ u.lift v).iff (b.visible _ (Sub.s V) _ _ u.lift v)

#print axioms Op.combine
#print axioms Closed.difference
end Flat

end OneY.WeakTR.Source
