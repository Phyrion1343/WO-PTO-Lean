import OneYTruth.OmegaPTO.FormulaSecond

/-! Reading the actual sentence in an arbitrary Raw structure.
Numerals are finite iterates of successor. Set quantification and
induction are relative to the given second-order domain. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Second Function Raw

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : Nat → N} {η : Nat → N → Prop} {P : N → Prop}

def num (A : Raw W) : Nat → N
  | 0 => A.zero
  | n+1 => A.S (num A n)

theorem graph_const (A : Raw W) (n : Nat) :
    W (runIndex (.const n)) = (fun _ y => num A n = y) := by
  have h (x : N) : A.run (.const n) x (num A n) := by
    induction n with
    | zero => exact (A.zero_eq _ _).mpr rfl
    | succ k ih =>
      exact (A.comp_eq _ _ _ _).mpr ⟨_,ih,(A.succ_eq _ _).mpr rfl⟩
  funext x y
  apply propext
  rw [A.graph]
  exact ⟨A.functional _ _ _ _ (h x),fun e => e ▸ h x⟩

def data (A : Raw W) (K r : Nat) (L E : N → Prop) : Data (language W K r L E) where
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  get := funext fun x => funext fun y => propext ((A.lookup_graph x y).trans eq_comm)
  layers := num A r
  arity := num A K
  z := A.zero
  S := A.S
  r_eq := graph_const A r
  k_eq := graph_const A K
  z_eq := funext fun x => funext fun y => propext ((A.zero_graph x y).trans eq_comm)
  s_eq := funext fun x => funext fun y => propext ((A.succ_graph x y).trans eq_comm)

theorem decode_eq (A : Raw W) (L : N → Prop) (x y : N) :
    decode W L x y ↔ L (A.pair x y) := by
  simp only [decode,A.fst_graph,A.snd_graph]
  constructor
  · rintro ⟨z,rfl,rfl,a⟩
    rwa [A.pair_unpair]
  · exact fun h => ⟨_,(A.left_pair x y).symm,(A.right_pair x y).symm,h⟩

theorem reflection_raw (A : Raw W) (K r : Nat) :
    (reflection K r).Real W D ρ η ↔ ∃ L, D L ∧ ∃ E, D E ∧
      (data A K r L E).Laws ∧ Induct D (decode W L) := by
  rw [real_reflection (fun _ => False)]
  exact exists_congr fun _ => and_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (Data.real_body _ _) Iff.rfl))

theorem graph_set (A : Raw W) [Nonempty N] (P : N → Prop) (i : Nat) :
    ∃ L, Definable W P L ∧ decode W L = W i := by
  have dl := Definable₂.rel W P fstIndex
  have dr := Definable₂.rel W P sndIndex
  rw [show W fstIndex = fun x y => A.left x = y from
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm)] at dl
  rw [show W sndIndex = fun x y => A.right x = y from
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)] at dr
  refine ⟨_,(Definable₂.rel W P i).pre dl dr,?_⟩
  funext x y
  apply propext
  rw [decode_eq A]
  simp [A.left_pair,A.right_pair]
theorem reflection_intro [Nonempty N] (A : Raw W) (K r lt i : Nat)
    (facts : ∀ ρ, body.Real (W ∘ symbols K r lt i) P ρ)
    (ti : Induct (Definable W P) (W lt)) :
    Valid W (Definable W P) (reflection K r) := by
  obtain ⟨L,l,hl⟩ := graph_set A P lt
  obtain ⟨E,e,he⟩ := graph_set A P i
  intro ρ η _
  let η' := update (update η 0 L) 1 E
  have eqL : decode W (η' 0) = W lt := by
    simp only [η',update_of_ne (show 0 ≠ 1 by decide),update_self]
    exact hl
  have eqE : decode W (η' 1) = W i := by
    simp only [η',update_self]
    exact he
  refine ⟨L,l,E,e,?_,?_⟩
  · exact (real_copy P K r eqL eqE _ _ safe_body).mpr (facts ρ)
  · apply real_wellFounded.mpr
    change Induct _ (decode W (η' 0))
    rwa [eqL]


theorem transfer_intro [Nonempty N] (A : Raw W) (h : Transfer standard W P)
    (K r lt i : Nat)
    (facts : ∀ ρ, body.Real (standard ∘ symbols K r lt i) (fun _ => False) ρ)
    (ti : Induct (Definable W P) (W lt)) :
    Valid W (Definable W P) (reflection K r) := by
  apply reflection_intro A K r lt i _ ti
  intro ρ
  let a := symbols K r lt i
  exact (PairClause.number_real W P a body ρ).mp (h.truth (PairClause.number a body)
    ((PairClause.number_pure a body).mpr pure)
    (fun σ => (PairClause.number_real standard _ a body σ).mpr (facts σ)) ρ)

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.reflection_raw
#print axioms OmegaY.PTO.Sentence.transfer_intro
