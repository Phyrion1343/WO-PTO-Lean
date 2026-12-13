import OmegaY.Keys

/-! The external finite-band schemes. The model can use a large carrier.
For the second-order assertion the carrier must be countable. -/
namespace OmegaY.PTO
open Keys

universe u
variable {X : Type u} [LinearOrder X] {K r n : Nat}

def Fits (q : Key K X) (x : X) : Prop :=
  Monotone (fun i => q i) ∧ ∀ i (y : X), q i = ↑y → y ≤ x

def high (K : Nat) (X : Type u) : Key K X := toLex fun _ => ⊤

def Earlier (j : Nat) (t : Key K X) (i : Nat) (q : Key K X) : Prop :=
  j < i ∨ (j = i ∧ t < q)

/-- Finite positive diagrams. We can ask for all true atoms at once
because the set of allowed templates and the set of bands are finite. -/
structure Bands (K r : Nat) (X : Type u) [LinearOrder X] where
  R : Nat → Key K X → X → X → Prop
  p : X
  E : X
  lt : p < E
  valid : ∀ {i q x y}, R i q x y → i < r ∧ Fits q x ∧ x < y
  weaken : ∀ {i q t x y}, R i q x y → Fits t x → t ≤ q → R i t x y
  initial : ∀ i, i < r → R i (high K X) p E
  reflect : ∀ {n} (f : Fin n → X) (c : Fin n) {i q u},
    StrictMono f → (∀ a, f a < u) → R i q (f c) u →
    ∃ g : Fin n → X, StrictMono g ∧ (∀ a, g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ j (t : Template K n) a z, R j (eval t f) (f a) (f z) → R j (eval t g) (g a) (g z)) ∧
      (∀ j (t : Template K n) a, Earlier j (eval t f) i q →
        R j (eval t f) (f a) u → R j (eval t g) (g a) (f c))

def HasBands (K r : Nat) : Prop :=
  ∃ (X : Type) (_ : LinearOrder X), Countable X ∧ WellFoundedLT X ∧ Nonempty (Bands K r X)

theorem high_fits (x : X) : Fits (high K X) x :=
  ⟨fun _ _ _ => le_rfl,fun i y h => by simp [high] at h⟩

theorem le_high (q : Key K X) : q ≤ high K X :=
  Pi.toLex_monotone (fun _ => le_top)

theorem Bands.start (W : Bands K r X) {i : Nat} (hi : i < r) {q : Key K X}
    (f : Fits q W.p) : W.R i q W.p W.E :=
  W.weaken (W.initial i hi) f (le_high _)

theorem Bands.reduce (W : Bands K r X) {i : Nat} {q : Key K X} {x y : X}
    (h : W.R i q x y) : ∃ z, z < x ∧ ∀ j, j < i → W.R j (high K X) x y →
      W.R j (high K X) z x := by
  obtain ⟨g,_,b,_,_,e⟩ := W.reflect (fun _ : Fin 1 => x) 0
    (fun a b t => (t.ne (Subsingleton.elim a b)).elim)
    (fun _ => (W.valid h).2.2) h
  exact ⟨g 0,b 0,fun j l a => e j (fun _ => none) 0 (.inl l) a⟩

end OmegaY.PTO
