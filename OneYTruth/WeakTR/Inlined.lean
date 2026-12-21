import OneYTruth.WeakTR.Pack

/-! Substitution for class names commutes with all the allowed quantifiers. -/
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

def interpret (B : Structure N R O) {C : Type} (f : C → Cl N R) : Structure N R C where
  eqN := B.eqN
  test := B.test
  mem := B.mem
  eqO := Eq
  lt _ _ := False
  rel _ u a := f (u 0) (a.num 0) (a.real 0)

abbrev wide (B : Structure N R O) := interpret B id
abbrev small (B : Structure N R O) := interpret B (Subtype.val : Subtype (Closed B) → _)

theorem eval {φ : Form} (l : Low φ) {C : Type} {M : Structure N R C}
    (a : M.eqN = B.eqN) (b : M.test = B.test) (c : M.mem = B.mem)
    (v : Val N R C) (w : Val N R (Cl N R)) (n : v.num = w.num) (r : v.real = w.real)
    (o : ∀ i, φ.free .ord i → atStage M (v.ord i) = w.ord i) :
    M.holds v φ ↔ (wide B).holds w φ := by
  induction l generalizing v w with
  | bot => rfl
  | equ => simp only [read_equ,n,a]; rfl
  | tst => simp only [read_tst,n,b]; rfl
  | bit => simp only [read_bit,n,r,c]; rfl
  | occ Z i X =>
    rw [read_occ,n,r,o Z (Or.inl ⟨rfl,0,rfl⟩)]
    rfl
  | imp _ _ x y =>
    exact imp_congr (x _ _ n r fun i h => o i (.inl h)) (y _ _ n r fun i h => o i (.inr h))
  | num i _ ih =>
    rw [Frame.holds,Frame.holds]
    exact forall_congr' fun k => ih _ _ (by simp [n]) r (fun j h => o j (by simp [F.free,h]))
  | real i _ ih =>
    rw [Frame.holds,Frame.holds]
    exact forall_congr' fun k => ih _ _ n (by simp [r]) (fun j h => o j (by simp [F.free,h]))

theorem expand_low (s : Basis B) {φ : Form} (l : Low φ)
    (v : X → Val N R (Cl N R))
    (n : ∀ i, Term U.num (fun x => (v x).num i))
    (r : ∀ i, Term U.real (fun x => (v x).real i))
    (o : ∀ i, Visible B U (fun x => (v x).ord i)) :
    Expr B U (fun x => (wide B).holds (v x) φ) := by
  induction l generalizing X U with
  | bot => exact .bot
  | equ i j => exact (Expr.eq (B:=B) (n i) (n j)).congr fun _ => (s.eq _ _).symm
  | tst t i j => exact .test t (n i) (n j)
  | bit i j => exact .bit (n i) (r j)
  | occ Z i j => exact Visible.use (o Z) (n i) (r j)
  | imp _ _ x y => exact .arrow (x v n r o) (y v n r o)
  | num i _ ih =>
    simp only [Frame.holds]
    apply Expr.num
    apply ih (U:=U.n) (fun x => {v x.1 with num := update (v x.1).num i x.2})
    · intro j
      by_cases e : j = i
      · subst j
        simp only [update_self]
        exact .inl (.inl rfl)
      simp only [update_of_ne e]
      exact (n j).along id
    · exact fun j => (r j).lift
    exact fun j => fun _ f => o j _ ((Sub.n U).trans f)
  | real i _ ih =>
    simp only [Frame.holds]
    apply Expr.real
    apply ih (U:=U.s) (fun x => {v x.1 with real := update (v x.1).real i x.2})
    · exact fun j => (n j).lift
    · intro j
      by_cases e : j = i
      · subst j
        simp only [update_self]
        exact .inl (.inl rfl)
      simp only [update_of_ne e]
      exact (r j).along id
    exact fun j => fun _ f => o j _ ((Sub.s U).trans f)

theorem variable_at {α : Type} {a : Set (X → α)} {f : X → α}
    (u : Term a f) (v : ℕ → α) (i j : ℕ) : Term a (fun x => update v i (f x) j) := by
  by_cases e : j = i
  · simpa only [e,update_self]
  simp only [update_of_ne e]
  exact Term.const _

def body (B : Structure N R O) (φ : Form) (n : ℕ → N) (r : ℕ → R) (w : ℕ → Rule N R)
    (i X : ℕ) : Rule N R :=
  fun E k Y => (wide B).holds ⟨update n i k,update r X Y,fun z => w z E⟩ φ

theorem body_op (s : Basis B) {φ : Form} (l : Low φ) (n : ℕ → N) (r : ℕ → R)
    (w : ℕ → Rule N R) (u : ∀ z, Op B (w z)) (i X : ℕ) : Op B (body B φ n r w i X) := by
  intro Y V E a Z T π f k t g d
  exact expand_low s l (fun y => ⟨update n i (k y),update r X (t y),fun z => w z (E (π y))⟩)
    (variable_at g n i) (variable_at d r X) fun z => Visible.weaken (u z a) f

def step (B : Structure N R O) (φ : Form) (n : ℕ → N) (r : ℕ → R) (w : ℕ → Rule N R) :
    Param N R :=
  fun E H k Y => (wide B).holds ⟨update n 0 k,update r 0 Y,update (fun z => w z E) 0 H⟩ φ

theorem step_op (s : Basis B) {φ : Form} (l : Low φ) (n : ℕ → N) (r : ℕ → R)
    (w : ℕ → Rule N R) (u : ∀ z, Op B (w z)) : Op₂ B (step B φ n r w) := by
  intro Y V E H a b Z T π f k t g d
  refine expand_low s l (fun y => ⟨update n 0 (k y),update r 0 (t y),
    update (fun z => w z (E (π y))) 0 (H (π y))⟩)
    (variable_at g n 0) (variable_at d r 0) ?_
  intro z
  by_cases e : z = 0
  · simp only [e,update_self]
    exact b.weaken f
  simp only [update_of_ne e]
  exact Visible.weaken (u z a) f

#print axioms body_op
#print axioms step_op
end Flat

end OneY.WeakTR.Source
