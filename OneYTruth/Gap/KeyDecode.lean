import OneYTruth.Gap.Recode

/-!
# Decoding finite key coordinates in arbitrary number models

For a fixed external dimension the positions below its numeral are
exactly the corresponding standard positions. No external induction
over the whole number order is used. Zero as an entry represents the
top coordinate. A successor denotes the label of its predecessor.
-/
namespace OmegaY.PTO.Gap.KeyDecode
open OneY.PairPTO.ACA InternalHull

variable {N X : Type} [LinearOrder N] [LinearOrder X] {W : ℕ → N → N → Prop}
  {A : Raw W} {E : X}

structure Numbers (A : Raw W) : Prop where
  agree : ∀ i j, W lessIndex i j ↔ i < j
  zero : ∀ i, ¬ W lessIndex i A.zero
  succ : ∀ i j, ¬ W lessIndex j (A.S i) ↔ W lessIndex i j
  pred : ∀ i, i = A.zero ∨ ∃ j, A.S j = i

namespace Numbers
variable (h : Numbers A)

include h in
theorem lt_succ (i j : N) : j < A.S i ↔ j ≤ i := by
  have s := h.succ i j
  rw [h.agree, h.agree] at s
  exact (not_iff_not.mp (s.trans not_le.symm))

include h in
theorem step (i : N) : i < A.S i := (h.lt_succ i i).mpr le_rfl

include h in
theorem ne_zero (i : N) : A.S i ≠ A.zero :=
  fun e => h.zero i ((h.agree _ _).mpr ((h.step i).trans_eq e))

include h in
theorem inj : Function.Injective A.S := by
  intro i j e
  exact le_antisymm ((h.lt_succ j i).mp ((h.step i).trans_eq e))
    ((h.lt_succ i j).mp ((h.step j).trans_eq e.symm))

include h in
theorem numerals : StrictMono (Sentence.num A) :=
  strictMono_nat_of_lt_succ fun n => h.step (Sentence.num A n)

include h in
theorem earlier (n : ℕ) (i : N) (l : i < Sentence.num A n) :
    ∃ j : Fin n, Sentence.num A j.val = i := by
  induction n with
  | zero => exact (h.zero i ((h.agree _ _).mpr l)).elim
  | succ n ih =>
    rcases ((h.lt_succ _ _).mp l).lt_or_eq with lt|rfl
    · obtain ⟨j,b⟩ := ih lt
      exact ⟨j.castSucc,b⟩
    · exact ⟨Fin.last n,rfl⟩

noncomputable def slots (n : ℕ) : Fin n ≃o Ix (Sentence.num A n) := by
  let f : Fin n → Ix (Sentence.num A n) := fun i => ⟨Sentence.num A i.val,h.numerals i.isLt⟩
  have mono : StrictMono f := fun _ _ b => h.numerals b
  refine mono.orderIsoOfSurjective f ?_
  intro i
  obtain ⟨j,b⟩ := h.earlier n i.val i.property
  exact ⟨j,Subtype.ext b⟩

theorem slots_val (n : ℕ) (i : Fin n) : (h.slots n i).val = Sentence.num A i.val := rfl

/- This witness only needs as many applications of append as the
external dimension. The internal storage can be nonstandard. -/
include h in
theorem constants (n : ℕ) (x : N) :
    ∃ c, ∀ i, W lessIndex i (Sentence.num A n) → A.lookup (A.pair c i) = x := by
  induction n with
  | zero => exact ⟨A.zero,fun i l => (h.zero i l).elim⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd,old⟩ := A.append c (Sentence.num A n) x
    refine ⟨d,fun i t => ?_⟩
    rcases ((h.lt_succ _ _).mp ((h.agree _ _).mp t)).lt_or_eq with l|rfl
    · have ok := (h.agree _ _).mpr l
      exact (old i ok).trans (hc i ok)
    · exact hd

include h in
theorem zeroKey (K r : ℕ) (L edges : N → Prop) :
    ∃ p, (Sentence.data A K r L edges).High p := by
  obtain ⟨p,b⟩ := h.constants K A.zero
  exact ⟨p,fun i l => (b i l).symm⟩

open Classical in
noncomputable def coord (_h : Numbers A) (e : N ≃ Set.Iic E) (i : N) : WithTop X :=
  if p : ∃ j, A.S j = i then ↑(e p.choose).val else ⊤

theorem coord_zero (e : N ≃ Set.Iic E) : h.coord e A.zero = ⊤ := by
  have no : ¬ ∃ j, A.S j = A.zero := fun ⟨j,t⟩ => h.ne_zero j t
  rw [coord,dif_neg no]

theorem coord_succ (e : N ≃ Set.Iic E) (i : N) : h.coord e (A.S i) = ↑(e i).val := by
  have yes : ∃ j, A.S j = A.S i := ⟨i,rfl⟩
  rw [coord,dif_pos yes,h.inj yes.choose_spec]

variable (K r : ℕ) (L edges : N → Prop) (e : N ≃ Set.Iic E)
  (order : ∀ i j, Sentence.decode W L i j ↔ (e i).val < (e j).val)

include order in
theorem coord_less (i j : N) :
    (Sentence.data A K r L edges).Lt i j ↔ h.coord e i < h.coord e j := by
  change (∃ a, A.S a = i ∧ (A.zero = j ∨ ∃ b, A.S b = j ∧ Sentence.decode W L a b)) ↔ _
  constructor
  · rintro ⟨a,rfl,t|⟨b,rfl,u⟩⟩
    · rw [← t,h.coord_zero,h.coord_succ]
      exact WithTop.coe_lt_top _
    · rw [h.coord_succ,h.coord_succ,WithTop.coe_lt_coe]
      exact (order _ _).mp u
  · intro l
    rcases h.pred i with rfl|⟨a,rfl⟩
    · rw [h.coord_zero] at l
      exact (not_lt_of_ge le_top l).elim
    refine ⟨a,rfl,?_⟩
    rcases h.pred j with t|⟨b,rfl⟩
    · exact .inl t.symm
    rw [h.coord_succ,h.coord_succ,WithTop.coe_lt_coe] at l
    exact .inr ⟨b,rfl,(order _ _).mpr l⟩

include order in
theorem coord_bound (i j : N) :
    (Sentence.data A K r L edges).Le i j ↔
    h.coord e i = ⊤ ∨ ∃ y : X, h.coord e i = ↑y ∧ y ≤ (e j).val := by
  change (A.zero = i ∨ ∃ a, A.S a = i ∧ (a = j ∨ Sentence.decode W L a j)) ↔ _
  constructor
  · rintro (t|⟨a,rfl,v⟩)
    · rw [← t]
      exact .inl (h.coord_zero e)
    refine .inr ⟨_,h.coord_succ e a,?_⟩
    rcases v with rfl | v
    · exact le_rfl
    · exact ((order a j).mp v).le
  · intro t
    rcases h.pred i with v|⟨a,rfl⟩
    · exact .inl v.symm
    rw [h.coord_succ] at t
    rcases t with z|⟨y,w,v⟩
    · exact (WithTop.coe_ne_top z).elim
    obtain rfl := WithTop.coe_injective w
    refine .inr ⟨a,rfl,?_⟩
    rcases v.lt_or_eq with l|q
    · exact .inr ((order a j).mpr l)
    · exact .inl (e.injective (Subtype.ext q))

end Numbers

omit [LinearOrder N] in
/-- The edge real is queried at the nested code ((j,q),(x,y)). -/
theorem edge_iff (A : Raw W) (K r : ℕ) (L edges : N → Prop) (j q x y : N) :
    (Sentence.data A K r L edges).R j q x y ↔ edges (A.pair (A.pair j q) (A.pair x y)) :=
  Sentence.decode_eq A edges (A.pair j q) (A.pair x y)

namespace Numbers
variable (h : Numbers A) (K r : ℕ) (L edges : N → Prop) (e : N ≃ Set.Iic E)
  (order : ∀ i j, Sentence.decode W L i j ↔ (e i).val < (e j).val)
  (S : InternalHull.Syntax N X K r) (R : InternalHull.Rel K r X)

/-- Assemble a reading from facts about raw numerical codes and the
stored relations. The arguments of the edge table are ordinary numbers,
including the code for the whole key. -/
noncomputable def reading
    (tab : ∀ j q x y, edges (A.pair (A.pair j q) (A.pair x y)) ↔
      ∃ t : j < Sentence.num A r,
        R (InternalHull.Price ((h.slots r).symm ⟨j,t⟩)
          (toLex fun i : Fin K => h.coord e (A.lookup (A.pair q (Sentence.num A i.val)))))
          (e x).val (e y).val)
    (tuple : ∀ n v, S.tuples n (fun i => (e (A.lookup (A.pair v i.val))).val))
    (encode : ∀ n (f : Tuple n X), S.tuples n f → Low f E →
      ∃ v, ∀ i : Ix n, (e (A.lookup (A.pair v i.val))).val = f i)
    (separate : ∀ n (f : Tuple n X), S.tuples n f → StrictMono f →
      ∀ b, b ≤ E → Low f b → ∀ p : Profile K r X, S.diagrams n (table R b p f)) :
    Reading S R (Sentence.data A K r L edges) E where
  e := e
  ord := order
  num := h.agree
  band := (h.slots r).symm
  slot := h.slots K
  coord := h.coord e
  zero := h.coord_zero e
  succ := h.coord_succ e
  less := h.coord_less K r L edges e order
  bound := h.coord_bound K r L edges e order
  zeroKey := h.zeroKey K r L edges
  tab j q x y := (edge_iff A K r L edges j q x y).trans (tab j q x y)
  tuple := tuple
  encode := encode
  separate := separate

end Numbers
#print axioms Numbers.reading
#print axioms Numbers.slots
#print axioms Numbers.coord_less
#print axioms Numbers.coord_bound
#print axioms Numbers.zeroKey
#print axioms edge_iff

end OmegaY.PTO.Gap.KeyDecode
