import OneY.PairPTO.Packages
import OneY.PairPTO.Replay

/-! All simultaneous invariants for the original pair proof, §§2–5.
Positions in this file are physical positions. Permanent names are
introduced only at the interface to the fair source schedule. -/
namespace OneY.PairPTO

open Components Scores

abbrev Activity := Nat → Nat → Nat → Prop
def live (n : Nat) (M : Prices) : Activity := fun i => Ticket n (M i)

structure Layout (r n z : Nat) (M : Prices) (D : Scores) (C : Nat → Nat)
    (T : Prices) (A : Activity) : Prop where
  inc : ∀ {x y}, x < y → y < n → C x < C y
  semantic : ∀ {p}, p < n → Packed D (r+2) z n C p (C p)
  layer : ∀ {i}, i < r → Interprets D z (i+1) n (M i) (A i) C (T i)
  service : ∀ {i p x}, i < r → A i p x → Packed D (r+2) z n C p (T i p x)

namespace Layout
variable {r n z w c u k θ : Nat} {M T : Prices} {D E : Scores}
  {C : Nat → Nat} {A : Activity}

theorem initial (r n : Nat) :
    Layout r n (3*n) Prices.full Scores.initial (fun x => 3*x)
      (fun _ p _ => 3*p) (live n Prices.full) where
  inc := by intros; omega
  semantic := fun h => Packed.initial _ h
  layer := by
    intro i hi
    apply full_initial
    · intros; rfl
    · intros; omega
    · intro x y hxy hy
      exact ⟨by omega,by omega,rfl⟩
    · intro x y hxy hy
      simp [Score.row, Scores.initial]
    · exact ((Scores.initial_valid (r+2) (3*n)).layer (show i+1 < r+2 by omega)).strict_rows
  service := by
    intro i p x _ h
    have b := (show Ticket n (Prices.full i) p x from h).bounds
    exact Packed.initial _ (by omega)

theorem frame (H : Layout r n z M D C T A) (src : M.Valid r n) (v : E.Valid (r+2) z)
    (eq : ∀ i x y, y < z → E i x y = D i x y) : Layout r n z M E C T A := by
  refine ⟨H.inc, fun hp => (H.semantic hp).frame eq, ?_,
    fun hi h => (H.service hi h).frame eq⟩
  intro i hi
  have R := H.layer hi
  have ve := v.layer (show i+1 < r+2 by omega)
  have full : ∀ {x y}, Score.Full (D (i+1)) z x y → Score.Full (E (i+1)) z x y := by
    intro x y h
    exact ⟨h.le,h.valid,by rw [eq _ _ _ h.valid, eq _ _ _ (Nat.lt_of_le_of_lt h.le h.valid),h.score]⟩
  refine ⟨R.toPlacement, fun h => full (R.serve h), ve.strict_rows,
    fun h => full (R.self h), fun h => Nat.le_of_eq (ve.row (H.semantic h).bound), ?_⟩
  intro p x y hxy hy hp
  have bound := H.inc hxy hy
  have ub := (H.semantic hy).bound
  have ht := (R.edge hxy hy hp)
  have q := (R.serve (R.registry.cover (edge_ticket
    (M := M i) (n := n) ⟨(src.layer hi).bound,(src.layer hi).same⟩ hxy hy hp).1)).le
  unfold Score.row
  rw [eq _ _ _ (show T i p x < z by omega), eq _ _ _ ub]
  exact ht

/-- A missing predecessor costs exactly one package issuance. On all
other layers the same actual preparation transports the old names. -/
theorem prepare (H : Layout r n z M D C T (live n M)) (src : M.Valid r n)
    (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n) (hk : k < r)
    (pay : θ+1 ≤ M k c u) :
    ∃ w E e U B, Prepare (r+2) z D w E e ∧ Layout r n w M E (e ∘ C) U B ∧
      ∀ p, θ = p+1 → B k p c := by
  have laws : ∀ {i}, i < r → Laws n (M i) :=
    fun hi => ⟨(src.layer hi).bound,(src.layer hi).same⟩
  have val : M k c u = M k c u - 1 + 1 := by omega
  rcases prepare_control (laws hk) hcu hu val (show θ ≤ M k c u - 1 by omega)
      with ready | ⟨p,q,hθ,missing,par,ready⟩
  · exact ⟨z,D,id,T,live n M,.refl,H,ready⟩
  have bq := par.ticket.bounds
  obtain ⟨w,E,e,x,y,fresh,pack⟩ :=
    (H.service hk par.ticket).issue v (by omega) H.inc par.greater (by omega)
  let U : Prices := fun i => if i = k then issue n (M k) (T k) e (T k q c)
    else fun a b => e (T i a b)
  let B : Activity := fun i => if i = k then Prepared n (M k) p c else Ticket n (M i)
  refine ⟨w,E,e,U,B,fresh.prep,⟨fun a b => fresh.prep.strict (H.inc a b),
    fun h => (H.semantic h).preserve v (by omega) fresh.prep,?_,?_⟩,?_⟩
  · intro i hi
    by_cases eq : i = k
    · subst i
      simp only [U,B,if_pos rfl]
      exact fresh.realization v (by omega) (H.layer hk) (laws hk) par missing
    · simp only [U,B,if_neg eq]
      exact fresh.prep.realization v (by omega) (H.layer hi) (laws hi)
  · intro i a b hi active
    by_cases eq : i = k
    · subst i
      simp only [B,if_pos rfl] at active
      simp only [U,if_pos rfl]
      rcases active with old | ⟨rfl,conn⟩
      · rw [issue_old old]
        exact (H.service hk old).preserve v (by omega) fresh.prep
      · rw [issue_fresh missing conn]
        exact pack
    · simp only [B,if_neg eq] at active
      simp only [U,if_neg eq]
      exact (H.service hi active).preserve v (by omega) fresh.prep
  · simpa only [B,if_pos rfl] using ready

end Layout
end OneY.PairPTO
