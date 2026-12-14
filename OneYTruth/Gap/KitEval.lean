import OneYTruth.Gap.RawLaws

/-!
# Comparing numbers inside a relational program model

No order-test clause or graph-test clause is assumed in the equations.
Three local induction instances give truncated subtraction. The tests
for less-than and equality then determine the semantics of every
program index, including programs that need not be total.
-/
namespace OmegaY.PTO.Gap.KitEval
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)
variable {N : Type} {K : Kit N} {L : N → N → Prop}

structure Equations (K : Kit N) : Prop where
  left_pair : ∀ a b, K.left (K.pair a b) = a
  right_pair : ∀ a b, K.right (K.pair a b) = b
  pair_unpair : ∀ a, K.pair (K.left a) (K.right a) = a
  functional : ∀ c x y z, K.run c x y → K.run c x z → y = z
  total : ∀ c, NoSearch c → ∀ x, ∃ y, K.run c x y
  zero_eq : ∀ x y, K.run .zero x y ↔ y = K.zero
  succ_eq : ∀ x y, K.run .succ x y ↔ y = K.S x
  left_eq : ∀ x y, K.run .left x y ↔ y = K.left x
  right_eq : ∀ x y, K.run .right x y ↔ y = K.right x
  pair_eq : ∀ c d x y, K.run (.pair c d) x y ↔
    ∃ u v, K.run c x u ∧ K.run d x v ∧ y = K.pair u v
  comp_eq : ∀ c d x y, K.run (.comp c d) x y ↔ ∃ u, K.run d x u ∧ K.run c u y
  prec_zero : ∀ c d a y, K.run (.prec c d) (K.pair a K.zero) y ↔ K.run c a y
  prec_succ : ∀ c d a i y, K.run (.prec c d) (K.pair a (K.S i)) y ↔
    ∃ u, K.run (.prec c d) (K.pair a i) u ∧ K.run d (K.pair a (K.pair i u)) y

structure Discrete (K : Kit N) (L : N → N → Prop) : Prop where
  lin : IsStrictTotalOrder N L
  zero : ∀ x, ¬L x K.zero
  succ : ∀ i j, ¬L j (K.S i) ↔ L i j
  pred : ∀ i, i = K.zero ∨ ∃ j, K.S j = i

def predecessor : Code := .comp (.prec .zero (.comp .left .right)) (.pair .zero .id)
def subtract : Code := .prec .id (.comp predecessor (.comp .right .right))
def sign : Code := .prec .zero (.const 1)

def subOf (K : Kit N) (x i y : N) := K.run subtract (K.pair x i) y

def Induced (K : Kit N) (P : N → Prop) :=
  P K.zero → (∀ i, P i → P (K.S i)) → ∀ i, P i

structure Induction (K : Kit N) (L : N → N → Prop) : Prop where
  zero : Induced K (fun i => subOf K K.zero i K.zero)
  shift : ∀ x, Induced K (fun i => ∀ y, subOf K (K.S x) (K.S i) y ↔ subOf K x i y)
  positive : Induced K (fun i => ∀ j, ¬ subOf K j i K.zero ↔ L i j)

def tests (K : Kit N) (i : ℕ) (x y : N) :=
  K.run (Denumerable.ofNat Code i) (K.pair x y) (K.S K.zero)

theorem test (K : Kit N) (c : Code) (x y : N) :
    tests K (indexOf c) x y ↔ K.run c (K.pair x y) (K.S K.zero) := by
  simp [tests,indexOf]

namespace Discrete
variable (d : Discrete K L)
include d

theorem pos (u : N) : L u (K.S u) :=
  Classical.byContradiction fun ne => d.lin.irrefl _ ((d.succ u u).mp ne)

theorem step_ne (u : N) : K.S u ≠ K.zero :=
  fun eq => d.zero u (eq ▸ d.pos u)

theorem zero_lt (x : N) : L K.zero x ↔ x ≠ K.zero :=
  ⟨fun h e => d.zero _ (e ▸ h),fun e => Classical.byContradiction fun l =>
    e (d.lin.trichotomous _ _ (d.zero _) l)⟩

theorem shift (x y : N) : L (K.S x) (K.S y) ↔ L x y := by
  exact (not_not.symm.trans (not_congr (d.succ y (K.S x)))).trans (d.succ x y)

end Discrete

namespace Equations
variable (q : Equations K) (d : Discrete K L) (h : Induction K L)
  {x y z i : N} {c f : Code}

include q

theorem unique (a : K.run c x y) : K.run c x z ↔ z = y :=
  ⟨fun b => q.functional _ _ _ _ b a,fun eq => eq.symm ▸ a⟩

theorem comp (a : K.run c x y) : K.run (.comp f c) x z ↔ K.run f y z := by
  rw [q.comp_eq]
  exact ⟨fun ⟨u,b,t⟩ => q.functional _ _ _ _ b a ▸ t,fun t => ⟨_,a,t⟩⟩

theorem pair (a : K.run c x y) (b : K.run f x z) : K.run (.pair c f) x (K.pair y z) :=
  (q.pair_eq _ _ _ _).mpr ⟨_,_,a,b,rfl⟩

theorem left (a b : N) : K.run .left (K.pair a b) a :=
  (q.left_eq _ _).mpr (q.left_pair _ _).symm

theorem right (a b : N) : K.run .right (K.pair a b) b :=
  (q.right_eq _ _).mpr (q.right_pair _ _).symm

theorem zero (a : N) : K.run .zero a K.zero := (q.zero_eq _ _).mpr rfl

theorem one (a : N) : K.run (.const 1) a (K.S K.zero) :=
  (q.comp_eq .succ .zero _ _).mpr ⟨_,q.zero a,(q.succ_eq _ _).mpr rfl⟩

theorem identity (a : N) : K.run .id a a :=
  (q.pair_eq .left .right _ _).mpr ⟨_,_,(q.left_eq _ _).mpr rfl,(q.right_eq _ _).mpr rfl,
    (q.pair_unpair _).symm⟩

theorem pred_zero : K.run predecessor K.zero K.zero := by
  rw [predecessor,q.comp (q.pair (q.zero _) (q.identity _)),q.prec_zero]
  exact q.zero _

theorem pred_step (i : N) : K.run predecessor (K.S i) i := by
  rw [predecessor,q.comp (q.pair (q.zero _) (q.identity _)),q.prec_succ]
  obtain ⟨v,t⟩ := q.total (.prec .zero (.comp .left .right))
    ⟨trivial,trivial,trivial⟩ (K.pair K.zero i)
  exact ⟨v,t,(q.comp (q.right _ _)).mpr (q.left i v)⟩

theorem sub_zero (x y : N) : subOf K x K.zero y ↔ y = x := by
  rw [subOf,subtract,q.prec_zero]
  exact q.unique (q.identity _)

theorem sub_succ (x i y : N) :
    subOf K x (K.S i) y ↔ ∃ u, subOf K x i u ∧ K.run predecessor u y := by
  rw [subOf,subtract,q.prec_succ]
  refine exists_congr fun u => and_congr Iff.rfl ?_
  exact q.comp ((q.comp (q.right x (K.pair i u))).mpr (q.right i u))

include h in
theorem zero_sub (i : N) : subOf K K.zero i K.zero := by
  apply h.zero _ _ i
  · exact (q.sub_zero _ _).mpr rfl
  · exact fun j l => (q.sub_succ _ _ _).mpr ⟨_,l,q.pred_zero⟩

include h in
theorem sub_shift (x i y : N) : subOf K (K.S x) (K.S i) y ↔ subOf K x i y := by
  apply h.shift x _ _ i y
  · intro z
    rw [q.sub_succ,q.sub_zero]
    simp only [q.sub_zero,exists_eq_left]
    exact q.unique (q.pred_step _)
  · intro j l z
    rw [q.sub_succ,q.sub_succ x j]
    exact exists_congr fun t => and_congr (l t) Iff.rfl

include d h in
theorem sub_positive (x i : N) : ¬subOf K x i K.zero ↔ L i x := by
  apply h.positive _ _ i x
  · intro j
    rw [q.sub_zero,d.zero_lt,eq_comm (a:=K.zero)]
  · intro j ih u
    rcases d.pred u with rfl|⟨k,rfl⟩
    · exact iff_of_false (fun a => a (q.zero_sub h _)) (d.zero _)
    · rw [q.sub_shift h,d.shift,ih]

theorem sign_zero : K.run sign (K.pair K.zero K.zero) K.zero := by
  rw [sign,q.prec_zero]
  exact q.zero _

theorem sign_step (i : N) : K.run sign (K.pair K.zero (K.S i)) (K.S K.zero) := by
  rw [sign,q.prec_succ]
  obtain ⟨u,t⟩ := q.total sign ⟨trivial,trivial,trivial⟩ (K.pair K.zero i)
  exact ⟨_,t,q.one _⟩

theorem order_eval {a b u : N} (l : subOf K b a u) (r : K.run sign (K.pair K.zero u) y) :
    K.run NatOrder.program (K.pair a b) y := by
  have m : K.run (.comp subtract (.pair .right .left)) (K.pair a b) u :=
    (q.comp (q.pair (q.right _ _) (q.left _ _))).mpr l
  exact (q.comp (q.pair (q.zero _) m)).mpr r

include d h

theorem order_pos (l : L x y) : K.run NatOrder.program (K.pair x y) (K.S K.zero) := by
  obtain ⟨v,m⟩ := q.total subtract (by simp [subtract,predecessor,Code.id,NoSearch]) (K.pair y x)
  rcases d.pred v with rfl|⟨u,rfl⟩
  · exact ((q.sub_positive d h _ _).mpr l m).elim
  exact q.order_eval m (q.sign_step u)

theorem order_neg (l : ¬ L x y) : K.run NatOrder.program (K.pair x y) K.zero :=
  q.order_eval (Classical.byContradiction fun a => l ((q.sub_positive d h _ _).mp a)) q.sign_zero

theorem less (x y : N) : K.run NatOrder.program (K.pair x y) (K.S K.zero) ↔ L x y := by
  refine ⟨fun b => Classical.byContradiction fun n => ?_,q.order_pos d h⟩
  exact d.step_ne _ (q.functional _ _ _ _ b (q.order_neg d h n))

theorem lessIndex_eq : tests K lessIndex = L :=
  funext fun x => funext fun y => propext ((test K _ x y).trans (q.less d h x y))

omit d h in
theorem or_zero (a : N) : K.run (.prec .id (.const 1)) (K.pair a K.zero) a := by
  rw [q.prec_zero]
  exact q.identity a

omit d h in
theorem or_one (a : N) : K.run (.prec .id (.const 1)) (K.pair a (K.S K.zero)) (K.S K.zero) := by
  rw [q.prec_succ]
  exact ⟨a,q.or_zero _,q.one _⟩

omit d h in
theorem invert_zero : K.run (.prec (.const 1) .zero) (K.pair K.zero K.zero) (K.S K.zero) := by
  rw [q.prec_zero]
  exact q.one _

omit d h in
theorem invert_one : K.run (.prec (.const 1) .zero) (K.pair K.zero (K.S K.zero)) K.zero := by
  rw [q.prec_succ]
  exact ⟨_,q.invert_zero,q.zero _⟩

omit d h in
theorem comparison {a b u v r : N}
    (l : K.run NatOrder.program (K.pair a b) u)
    (g : K.run NatOrder.program (K.pair b a) v)
    (o : K.run (.prec .id (.const 1)) (K.pair u v) r)
    (inv : K.run (.prec (.const 1) .zero) (K.pair K.zero r) y) :
    K.run Raw.equalCode (K.pair a b) y := by
  have s : K.run (.comp NatOrder.program (.pair .right .left)) (K.pair a b) v :=
    (q.comp (q.pair (q.right _ _) (q.left _ _))).mpr g
  have e := (q.comp (q.pair l s)).mpr o
  exact (q.comp (q.pair (q.zero _) e)).mpr inv

theorem same (a : N) : K.run Raw.equalCode (K.pair a a) (K.S K.zero) :=
  q.comparison (q.order_neg d h (d.lin.irrefl a)) (q.order_neg d h (d.lin.irrefl a))
    (q.or_zero _) q.invert_zero

theorem different (a b : N) (e : a ≠ b) : K.run Raw.equalCode (K.pair a b) K.zero := by
  by_cases l : L a b
  · have n : ¬ L b a := fun x => d.lin.irrefl _ (d.lin.trans _ _ _ l x)
    exact q.comparison (q.order_pos d h l) (q.order_neg d h n) (q.or_zero _) q.invert_one
  have g : L b a := Classical.byContradiction fun n => e (d.lin.trichotomous _ _ l n)
  exact q.comparison (q.order_neg d h l) (q.order_pos d h g) (q.or_one _) q.invert_one

theorem equal (x y : N) : K.run Raw.equalCode (K.pair x y) (K.S K.zero) ↔ x = y := by
  refine ⟨fun t => Classical.byContradiction fun n => ?_,fun e => e ▸ q.same d h x⟩
  exact d.step_ne _ (q.functional _ _ _ _ t (q.different d h x y n))

theorem graph (c : Code) (x y : N) : tests K (Raw.runIndex c) x y ↔ K.run c x y := by
  rw [Raw.runIndex,test,Raw.runCode,q.comp_eq]
  constructor
  · rintro ⟨p,s,a⟩
    obtain ⟨u,v,b,e,rfl⟩ := (q.pair_eq _ _ _ _).mp s
    have eq := (q.equal d h _ _).mp a
    subst v
    obtain rfl := q.functional _ _ _ _ e (q.right x y)
    exact (q.comp (q.left _ _)).mp b
  intro u
  exact ⟨_,q.pair ((q.comp (q.left x y)).mpr u) (q.right x y),q.same d h y⟩

end Equations

/-- Remaining properties of the concrete pairing, lookup and search operations.
The order in all four uses is the given relation on numbers. -/
structure Coding (K : Kit N) (L : N → N → Prop) : Prop where
  left_le : ∀ a b, ¬ L (K.pair a b) a
  right_le : ∀ a b, ¬ L (K.pair a b) b
  append : ∀ c n x, ∃ u, K.lookup (K.pair u n) = x ∧
    ∀ i, L i n → K.lookup (K.pair u i) = K.lookup (K.pair c i)
  lookup : ∀ x y, K.run Raw.lookupCode x y ↔ y = K.lookup x
  rfind_eq : ∀ c a m y, K.run (.rfind' c) (K.pair a m) y ↔
    ¬ L y m ∧ K.run c (K.pair a y) K.zero ∧
      ∀ t, ¬ L t m → L t y → ∃ v, K.run c (K.pair a t) v ∧ v ≠ K.zero

variable (q : Equations K) (d : Discrete K L) (h : Induction K L) (e : Coding K L)

def raw : Raw (tests K) where
  toKit := K
  left_pair := q.left_pair
  right_pair := q.right_pair
  pair_unpair := q.pair_unpair
  left_le := by rw [q.lessIndex_eq d h]; exact e.left_le
  right_le := by rw [q.lessIndex_eq d h]; exact e.right_le
  append := by rw [q.lessIndex_eq d h]; exact e.append
  functional := q.functional
  total := q.total
  test := test K
  graph := q.graph d h
  zero_graph x y := (q.graph d h .zero x y).trans (q.zero_eq x y)
  succ_graph x y := (q.graph d h .succ x y).trans (q.succ_eq x y)
  fst_graph x y := (q.graph d h .left x y).trans (q.left_eq x y)
  snd_graph x y := (q.graph d h .right x y).trans (q.right_eq x y)
  lookup_graph x y := (q.graph d h Raw.lookupCode x y).trans (e.lookup x y)
  zero_eq := q.zero_eq
  succ_eq := q.succ_eq
  left_eq := q.left_eq
  right_eq := q.right_eq
  pair_eq := q.pair_eq
  comp_eq := q.comp_eq
  prec_zero := q.prec_zero
  prec_succ := q.prec_succ
  rfind_eq := by rw [q.lessIndex_eq d h]; exact e.rfind_eq

theorem pa (law : PA.PairLaw (raw q d h e) (PA.numbers _)) (D : (N → Prop) → Prop) :
    ∀ p ∈ paBase, Valid (tests K) D p := by
  apply RawLaws.pa (raw q d h e) _ _ _ _ law D
  · rw [q.lessIndex_eq d h]
    exact d.lin
  · rw [q.lessIndex_eq d h]
    exact d.zero
  · rw [q.lessIndex_eq d h]
    exact d.succ
  · exact d.pred

#print axioms Equations.lessIndex_eq
#print axioms Equations.equal
#print axioms Equations.graph
#print axioms raw
#print axioms pa
end OmegaY.PTO.Gap.KitEval
