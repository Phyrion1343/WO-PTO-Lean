import OneYTruth.ACA.RawClauses

/-! The first-order relational base uses one schema with two program
indices. The tag makes testing instances a bounded syntactic procedure.
-/
namespace OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)
open Raw Denumerable
namespace RawSyntax

variable {N : Type} {W : Nat → N → N → Prop}

private def reading (R : Raw W) : Core W where
  zero := R.zero
  S := R.S
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,
    funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)⟩
  lookup := R.lookup
  z := funext fun x => funext fun y => propext ((R.zero_graph x y).trans eq_comm)
  s := funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
  u := funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
  single c x y z e f := R.functional c x y z ((R.graph _ _ _).mp e) ((R.graph _ _ _).mp f)
  total c e x := by
    obtain ⟨y,g⟩ := R.total c e x
    exact ⟨y,(R.graph c x y).mpr g⟩

theorem laws_standard (c d : Code) (ρ : Nat → Nat) :
    (laws c d).Real standard (fun _ => False) ρ := by
  let A := reading standardModel
  let R := standardModel
  simp only [laws,Fml.Real,basic_real,real_order A,real_coding A,real_test A,real_eval A,
    real_recurse A,real_search A]
  refine ⟨⟨A.single c,A.total _ (noSearch c),?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [A.z]
  · exact fun x y => ⟨_,(A.G.graph x y _).mp rfl⟩
  · intro x y a b h k
    exact ((A.G.graph x y _).mpr h).symm.trans ((A.G.graph x y _).mpr k)
  · rw [standard_less]
    refine ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,Nat.lt_trichotomy,
      fun _ => Nat.not_lt_zero _,fun i j => ?_,fun i => ?_⟩
    · change ¬ j < i.succ ↔ i < j
      omega
    · cases i with
      | zero => exact .inl rfl
      | succ i => exact .inr ⟨i,rfl⟩
  · exact ⟨fun a b => ⟨R.left_le a b,R.right_le a b⟩,R.append⟩
  · simp only [R.graph]
    exact R.test c
  · simp only [R.graph]
    refine ⟨fun x y => (R.pair_eq c d x y).trans ?_,R.comp_eq c d⟩
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl eq_comm)
  · simp only [R.graph]
    exact ⟨R.prec_zero c d,R.prec_succ c d⟩
  · simp only [R.graph]
    exact R.rfind_eq c

def tag (i : Nat) : Fml := Transfer.all' i (.eq i i)

def sentence (c d : Code) : Formula :=
  liftF ((tag (Nat.pair (indexOf c) (indexOf d))).and (laws c d))

def header : Formula → Nat
  | .and (.neg (.ex i _)) _ => i
  | _ => 0

theorem sentence_pure (c d : Code) :
    ((tag (Nat.pair (indexOf c) (indexOf d))).and (laws c d)).Pure :=
  ⟨trivial,pure c d⟩

end RawSyntax
open RawSyntax

def rawBase : Set Formula := fun p =>
  p = sentence (ofNat Code (header p).unpair.1) (ofNat Code (header p).unpair.2)

instance raw_decidable : DecidablePred rawBase :=
  fun p => inferInstanceAs (Decidable (p =
    sentence (ofNat Code (header p).unpair.1) (ofNat Code (header p).unpair.2)))

theorem raw_sentence (c d : Code) : sentence c d ∈ rawBase := by
  change sentence c d = sentence
    (ofNat Code (Nat.pair (indexOf c) (indexOf d)).unpair.1)
    (ofNat Code (Nat.pair (indexOf c) (indexOf d)).unpair.2)
  simp [indexOf]

theorem raw_correct : Correct rawBase := by
  intro p hp
  change rawBase p at hp
  unfold rawBase at hp
  rw [hp]
  obtain ⟨a,b⟩ := lift_pure _ (sentence_pure
    (ofNat Code (header p).unpair.1) (ofNat Code (header p).unpair.2))
  refine ⟨a,fun ρ => ?_⟩
  rw [sentence,b,Fml.Real]
  exact ⟨(Transfer.real_all _ _ _).mpr (fun _ => rfl),laws_standard _ _ _⟩

theorem ModelOf.raw {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
    {D : (N → Prop) → Prop} (m : ModelOf rawBase W D) :
    ∃ R : Raw W, IsStrictTotalOrder N (W lessIndex) ∧ (∀ x, ¬ W lessIndex x R.zero) ∧
      (∀ i j, ¬ W lessIndex j (R.S i) ↔ W lessIndex i j) ∧
      ∀ i, i = R.zero ∨ ∃ j, R.S j = i := by
  obtain ⟨X,hX⟩ := m.existsSet
  have facts (c d : Code) (ρ : Nat → N) :
      (laws c d).Real W (fun _ => False) ρ := by
    have inst := m.base _ (.number (raw_sentence c d)) ρ (fun _ => X) (fun _ => hX)
    have e := (Formula.forget_real _ (raw_correct _ (raw_sentence c d)).1 W D
      (fun _ => False) ρ (fun _ => X)).mp inst
    rw [sentence,(lift_pure _ (sentence_pure c d)).2,Fml.Real] at e
    exact e.2
  obtain ⟨A⟩ := core (W := W) (fun c ρ => (facts c .zero ρ).1)
  let ρ := fun _ : Nat => Classical.arbitrary N
  have b (c d : Code) := facts c d ρ
  simp only [laws,Fml.Real,real_order A,real_coding A,real_test A,real_eval A,
    real_recurse A,real_search A] at b
  obtain ⟨_,⟨irr,tr,tri,zero,succ,pred⟩,⟨le,app⟩,_⟩ := b .zero .zero
  have z (x y) : W zeroIndex x y ↔ y = A.zero := by rw [A.z]; exact eq_comm
  have s (x y) : W succIndex x y ↔ y = A.S x := by rw [A.s]; exact eq_comm
  have l (x y) : W fstIndex x y ↔ y = A.G.left x := by rw [A.G.L]; exact eq_comm
  have r (x y) : W sndIndex x y ↔ y = A.G.right x := by rw [A.G.R]; exact eq_comm
  let R : Raw W := {
    zero := A.zero
    S := A.S
    pair := A.G.pair
    left := A.G.left
    right := A.G.right
    lookup := A.lookup
    run := fun c => W (runIndex c)
    left_pair := A.G.fst
    right_pair := A.G.snd
    pair_unpair := A.G.inv
    left_le := fun x y => (le x y).1
    right_le := fun x y => (le x y).2
    append := app
    functional := A.single
    total := A.total
    test := fun c => (b c .zero).2.2.2.1
    graph := fun _ _ _ => Iff.rfl
    zero_graph := z
    succ_graph := s
    fst_graph := l
    snd_graph := r
    lookup_graph := by intro x y; rw [A.u]; exact eq_comm
    zero_eq := z
    succ_eq := s
    left_eq := l
    right_eq := r
    pair_eq := fun c d x y => ((b c d).2.2.2.2.1.1 x y).trans
      (exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl eq_comm))
    comp_eq := fun c d => (b c d).2.2.2.2.1.2
    prec_zero := fun c d => (b c d).2.2.2.2.2.1.1
    prec_succ := fun c d => (b c d).2.2.2.2.2.1.2
    rfind_eq := fun c => (b c .zero).2.2.2.2.2.2}
  exact ⟨R,{irrefl := irr, trans := tr, trichotomous := fun x y a b =>
    ((tri x y).resolve_left a).resolve_right b},zero,succ,pred⟩

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.raw_correct
#print axioms OneY.PairPTO.ACA.Second.ModelOf.raw
