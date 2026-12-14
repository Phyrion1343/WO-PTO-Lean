import OneYTruth.Gap.Rank

/-!
# Refining the final digit of a uniform Gap address (§§8.2–8.3)

The block coordinate and k old ordinal coordinates are followed by a
final old digit, refined by one possibly nonstandard depth index. The refined stage
still uses k+2 coordinates in total. The abstract statements do not assume
external well-foundedness of the depth, block or digit orders.
-/
namespace OmegaY.PTO.Gap.Refine
open Ordinal Uniform
open scoped Ordinal
universe u v w

/-- A bounded offset η and the elementary arithmetic for B·ξ + η.
The abstract laws hold for any positive stride B, with no division needed. -/
structure Space (I : Type u) (D : Type v) [LinearOrder I] [LinearOrder D] where
  add : I → I → I
  inc : ∀ a, StrictMono (add a)
  grows : ∀ a b, a ≤ add a b
  stride : I
  scale : I → I
  next : ∀ {x y}, x < y → add (scale x) stride ≤ scale y
  offset : D → I
  ordered : StrictMono offset
  bounded : ∀ d, offset d < stride

abbrev Base (N : Type w) (I : Type u) (k : ℕ) :=
  Lex (N × Lex (Fin (k+1) → I))

abbrev Timed (N : Type w) (I : Type u) (k : ℕ) (D : Type v) :=
  Lex (Base N I k × D)

namespace Space

variable {N : Type w} {I : Type u} {D : Type v} [LinearOrder I] [LinearOrder D]
  {k : ℕ} (s : Space I D)

def tick (x : I) (e : D) : I := s.add (s.scale x) (s.offset e)

theorem tick_mono (x : I) : StrictMono (s.tick x) := (s.inc _).comp s.ordered

theorem disjoint {x y : I} (l : x < y) (e f : D) : s.tick x e < s.tick y f :=
  ((s.inc _ (s.bounded e)).trans_le (s.next l)).trans_le (s.grows _ _)

def replace (v : Lex (Fin (k+1) → I)) (e : D) : Lex (Fin (k+1) → I) :=
  toLex fun i => if i = Fin.last k then s.tick (ofLex v i) e else ofLex v i

theorem before (v : Lex (Fin (k+1) → I)) (e : D) {i : Fin (k+1)}
    (l : i < Fin.last k) : ofLex (s.replace v e) i = ofLex v i := if_neg l.ne

theorem last (v : Lex (Fin (k+1) → I)) (e : D) :
    ofLex (s.replace v e) (Fin.last k) = s.tick (ofLex v (Fin.last k)) e := if_pos rfl

theorem depth_lt (v : Lex (Fin (k+1) → I)) {e f : D} (l : e < f) :
    s.replace v e < s.replace v f := by
  refine ⟨Fin.last k, fun j hj => (s.before _ _ hj).trans (s.before _ _ hj).symm,?_⟩
  exact (s.last _ _).trans_lt ((s.tick_mono _ l).trans_eq (s.last _ _).symm)

theorem earlier {v z : Lex (Fin (k+1) → I)} (h : v < z) (e f : D) :
    s.replace v e < s.replace z f := by
  obtain ⟨i,pre,l⟩ := h
  refine ⟨i,?_,?_⟩
  · intro j hj
    have jj := hj.trans_le (Fin.le_last i)
    exact (s.before _ _ jj).trans ((pre _ hj).trans (s.before _ _ jj).symm)
  · rcases (Fin.le_last i).lt_or_eq with lt|eq
    · exact (s.before _ _ lt).trans_lt (l.trans_eq (s.before _ _ lt).symm)
    · subst i
      exact (s.last _ _).trans_lt ((s.disjoint l e f).trans_eq (s.last _ _).symm)

def place (x : Timed N I k D) : Base N I k :=
  toLex ((ofLex (ofLex x).1).1, s.replace (ofLex (ofLex x).1).2 (ofLex x).2)

theorem block (x : Timed N I k D) :
    (ofLex (s.place x)).1 = (ofLex (ofLex x).1).1 := rfl

theorem strict [LinearOrder N] :
    StrictMono (s.place (N:=N) (k:=k)) := by
  intro x y l
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases Prod.Lex.lt_iff.mp l with a|⟨eq,h⟩
  · rcases Prod.Lex.lt_iff.mp a with b|⟨eq,b⟩
    · exact Or.inl b
    · exact Or.inr ⟨eq,s.earlier b _ _⟩
  · simp only [eq]
    exact Or.inr ⟨True.intro,s.depth_lt _ h⟩

end Space

/-! A concrete ordinal instance. Every offset below ω² is allowed. -/
abbrev Small (a : Ordinal.{u}) := {x : Ordinal.{u} // x < a}

noncomputable def ordinalSpace {a B : Ordinal.{u}} (h : OneYTruth.Gap.Clock.Head a)
    (_pos : 0 < B) (hb : B < a) : Space (Small a) (Small B) where
  add x y := ⟨x.val + y.val,
    isPrincipal_add_of_isPrincipal_mul h.closed h.two_lt.ne' x.property y.property⟩
  inc x := fun y z l => show x.val + y.val < x.val + z.val from
    (add_lt_add_iff_left _).mpr (show y.val < z.val from l)
  grows x y := show x.val ≤ x.val + y.val from le_self_add
  stride := ⟨B,hb⟩
  scale x := ⟨B * x.val,h.closed hb x.property⟩
  next := by
    intro x y l
    change B * x.val + B ≤ B * y.val
    rw [← mul_add_one,← Order.succ_eq_add_one]
    exact mul_le_mul_right (Order.succ_le_iff.mpr (show x.val < y.val from l)) B
  offset e := ⟨e.val,e.property.trans hb⟩
  ordered := fun _ _ l => l
  bounded e := e.property

noncomputable def omegaSquare {a : Ordinal.{u}} (h : OneYTruth.Gap.Clock.Head a) :
    Space (Small a) (Small (ω ^ (2 : ℕ))) :=
  ordinalSpace h (by rw [pow_two]; exact mul_pos omega0_pos omega0_pos) h.sq_lt

theorem omegaSquare_tick {a : Ordinal.{u}} (h : OneYTruth.Gap.Clock.Head a)
    (x : Small a) (e : Small (ω ^ (2 : ℕ))) :
    ((omegaSquare h).tick x e).val = ω ^ (2 : ℕ) * x.val + e.val := rfl

theorem omegaSquare_order {a : Ordinal.{u}} (h : OneYTruth.Gap.Clock.Head a)
    (k : ℕ) : StrictMono ((omegaSquare h).place (N:=ℕ) (k:=k)) :=
  (omegaSquare h).strict

/-- The three passes at one level: syntax at each depth, then equality
of candidate extensions, then membership by the new equality (§9.1). -/
structure Passes (N : Type w) (D : Type v) [LinearOrder N] [LinearOrder D] where
  syntaxAt : N → D
  eqAt : D
  memAt : D
  syntax_order : StrictMono syntaxAt
  syntax_eq : ∀ n, syntaxAt n < eqAt
  eq_mem : eqAt < memAt

private theorem room : ω + 1 < (ω : Ordinal.{u}) ^ (2 : ℕ) := by
  have h : (2 : Ordinal.{u}) < ω := by simpa using natCast_lt_omega0.{u} 2
  rw [pow_two]
  have l := mul_lt_mul_of_pos_left h omega0_pos
  rw [Ordinal.mul_two] at l
  exact ((add_lt_add_iff_left _).mpr one_lt_omega0).trans l

private theorem up : (ω : Ordinal.{u}) < ω + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ _

noncomputable def standardPasses : Passes ℕ (Small ((ω : Ordinal.{u}) ^ (2 : ℕ))) where
  syntaxAt n := ⟨n,(natCast_lt_omega0 n).trans ((up).trans room)⟩
  eqAt := ⟨ω,(up).trans room⟩
  memAt := ⟨ω+1,room⟩
  syntax_order := fun {i j} h => show (i : Ordinal.{u}) < j from Nat.cast_lt.mpr h
  syntax_eq n := natCast_lt_omega0 n
  eq_mem := up

/-- Every call to a preceding pass or earlier level goes to a strictly
earlier address, even when the depth order is nonstandard. -/
theorem schedule {I : Type u} {D : Type v} {N : Type w} [LinearOrder I]
    [LinearOrder D] [LinearOrder N] {k : ℕ} (s : Space I D) (p : Passes N D)
    (x : Base N I k) :
    (StrictMono fun n => s.place (toLex (x,p.syntaxAt n))) ∧
    (∀ n, s.place (toLex (x,p.syntaxAt n)) < s.place (toLex (x,p.eqAt))) ∧
    s.place (toLex (x,p.eqAt)) < s.place (toLex (x,p.memAt)) ∧
    (∀ y : Base N I k, y < x → ∀ d e : D, s.place (toLex (y,d)) < s.place (toLex (x,e))) := by
  have inc : StrictMono (fun d : D => s.place (toLex (x,d))) :=
    fun _ _ h => s.strict (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))
  exact ⟨inc.comp p.syntax_order,fun n => inc (p.syntax_eq n),inc p.eq_mem,
    fun _ l _ _ => s.strict (Prod.Lex.toLex_lt_toLex.mpr (.inl l))⟩

/-! Use the actual rank of §7 to translate the full refined history. -/
variable {N I O D K Z : Type} [LinearOrder N] [LinearOrder I] [LinearOrder O]
    [LinearOrder D] {k : ℕ}

theorem timed_recursion (s : Space I D) (codes : Rank.Family I K O)
    (A : Accum I) {cast : N → I} (hc : StrictMono cast)
    (F : Timed N I k D → Z → (Timed N I k D → Z → Prop) → Prop)
    (R : Lex (Fin (k+2) → O) → Z → Prop)
    (sol : ∀ j z, Monotone (ofLex j) →
      (R j z ↔ translate (A.stage cast codes.rank) (translate s.place F) j z (prev R j))) :
    ∃ H, ∀ i z, H i z ↔ F i z (prev H i) := by
  obtain ⟨Q,h⟩ := codes.recursion A hc (translate s.place F) R sol
  exact ⟨fun i => Q (s.place i),pullback s.strict F Q (fun _ _ => h _ _)⟩

#print axioms Space.strict
#print axioms omegaSquare_order
#print axioms standardPasses
#print axioms schedule
#print axioms timed_recursion
end OmegaY.PTO.Gap.Refine
