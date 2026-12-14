import OneYTruth.Gap.Blocks

/-!
# A same-arity clock for padded reflection keys
A nonempty ordinary prefix followed by top markers is encoded by an odd
last digit on that prefix. The all-top case is evaluated after the recursion.
The proof works on the actual keys in the verified ω-Y library.
-/
namespace OmegaY.PTO.Gap.Markers
open Ordinal OmegaY.Keys

abbrev O := Ordinal.{0}
variable {k : ℕ} {p q : Key k O}
noncomputable section

/-- A flag records whether the *next* coordinate is top. -/
def stop (q : Key k O) (i : Fin k) : Prop :=
  ∃ j : Fin k, j.val = i.val + 1 ∧ q j = ⊤

open scoped Classical in
def bit (q : Key k O) (i : Fin k) : O := if stop q i then 1 else 0

def clock (q : Key k O) (i : Fin k) : O :=
  WithTop.recTopCoe (C := fun _ : WithTop O => O) 0 (fun a => 2 * a + bit q i) (q i)

theorem digit {i : Fin k} {a : O} (h : q i = ↑a) :
    clock q i = 2 * a + bit q i := by rw [clock,h]; rfl

theorem digit_between {i : Fin k} {a : O} (h : q i = ↑a) :
    2 * a ≤ clock q i ∧ clock q i < 2 * (a + 1) := by
  rw [digit h,mul_add_one]
  refine ⟨le_self_add, (add_lt_add_iff_left _).mpr ?_⟩
  unfold bit
  split
  · exact one_lt_two
  · exact zero_lt_one.trans one_lt_two

theorem eq_early {i j : Fin k} (pre : ∀ t, t < i → p t = q t)
    (h : j.val + 1 < i.val) : clock p j = clock q j := by
  have same : stop p j ↔ stop q j := by
    unfold stop
    constructor
    · rintro ⟨l,e,t⟩
      exact ⟨l,e,(pre l (show l.val < i.val by omega)).symm.trans t⟩
    · rintro ⟨l,e,t⟩
      exact ⟨l,e,(pre l (show l.val < i.val by omega)).trans t⟩
  have bit_eq : bit p j = bit q j := by
    by_cases l : stop p j
    · simp [bit,l,same.mp l]
    · simp [bit,l,mt same.mpr l]
  unfold clock
  rw [pre j (show j.val < i.val by omega), bit_eq]

theorem ordinary_lt {i : Fin k} (pre : ∀ t, t < i → p t = q t)
    {a b : O} (pa : p i = ↑a) (qb : q i = ↑b) (l : a < b) :
    toLex (clock p) < toLex (clock q) := by
  refine ⟨i, ?_, (digit_between pa).2.trans_le ?_⟩
  · intro j hj
    have h : j.val < i.val := hj
    rcases (Nat.succ_le_of_lt h).lt_or_eq with small | e
    · exact eq_early pre small
    have no {v : Key k O} {x : O} (u : v i = ↑x) : ¬ stop v j := by
      rintro ⟨t,g,w⟩
      obtain rfl : t = i := Fin.ext (g.trans e)
      exact WithTop.coe_ne_top (u.symm.trans w)
    change clock p j = clock q j
    have be : bit p j = bit q j := by simp [bit,no pa,no qb]
    unfold clock
    rw [pre j hj,be]
  · have s : a + 1 ≤ b := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_iff.mpr l
    exact (mul_le_mul_right s _).trans (digit_between qb).1

/-- If a top marker first occurs in the larger key, the immediately
preceding digit of the larger key is strictly larger after encoding. -/
theorem boundary_lt (hp : Monotone (fun i => p i)) (hm : Monotone (fun i => q i)) (real : ∃ t, q t ≠ ⊤)
    {i : Fin k} (pre : ∀ t, t < i → p t = q t) (pa : p i ≠ ⊤) (qb : q i = ⊤) :
    toLex (clock p) < toLex (clock q) := by
  obtain ⟨t,ht⟩ := real
  have before : t < i := lt_of_not_ge (fun h => ht (WithTop.top_le_iff.mp (qb ▸ hm h)))
  let j : Fin k := ⟨i.val - 1, by omega⟩
  have ji : j < i := by change i.val - 1 < i.val; omega
  have adj : i.val = j.val + 1 := by change i.val = i.val - 1 + 1; omega
  have jr : q j ≠ ⊤ := by
    intro e
    have r : p j ≤ p i := hp ji.le
    rw [pre j ji,e] at r
    exact pa (WithTop.top_le_iff.mp r)
  obtain ⟨x,hx⟩ := WithTop.ne_top_iff_exists.mp jr
  have no : ¬ stop p j := by
    rintro ⟨v,l,w⟩
    exact pa ((congrArg (fun a => p a) (Fin.ext (adj.trans l.symm))).trans w)
  have yes : stop q j := ⟨i,adj,qb⟩
  refine ⟨j,fun u hu => eq_early pre (by omega),?_⟩
  change clock p j < clock q j
  rw [digit ((pre j ji).trans hx.symm),digit hx.symm]
  simp [bit,no,yes]

theorem strict (hp : Monotone (fun i => p i)) (hm : Monotone (fun i => q i)) (real : ∃ t, q t ≠ ⊤) (l : p < q) :
    toLex (clock p) < toLex (clock q) := by
  obtain ⟨i,pre,lt⟩ := l
  have pa : p i ≠ ⊤ := (lt_of_lt_of_le lt le_top).ne
  by_cases qb : q i = ⊤
  · exact boundary_lt hp hm real pre pa qb
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp pa
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp qb
  exact ordinary_lt pre ha.symm hb.symm (WithTop.coe_lt_coe.mp (ha.trans_lt (lt.trans_eq hb.symm)))

/-- The remaining key is precisely the greatest one, handled by a
single first-order definition with access to every finished row. -/
theorem exceptional : ¬ (∃ t, q t ≠ ⊤) ↔ q = high k O := by
  constructor
  · intro h
    funext i
    exact Classical.byContradiction (fun l => h ⟨i,l⟩)
  · rintro rfl ⟨i,bad⟩
    exact bad rfl

/-- Universal digit padding handles any number of ordinary bands. -/
theorem stage_strict (hp : Monotone (fun i => p i)) (hq : Monotone (fun i => q i))
    (real : q ≠ high k O) (l : p < q) :
    toLex (Blocks.encode (clock p)) < toLex (Blocks.encode (clock q)) :=
  Blocks.increasing (strict hp hq (Classical.byContradiction fun h => real (exceptional.mp h)) l)

end
#print axioms stage_strict
#print axioms strict
#print axioms exceptional
end OmegaY.PTO.Gap.Markers
