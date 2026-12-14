import OneYTruth.Gap.Head

/-!
# The finite grid of (2.1) as a pure membership formula

Variables 0, 1, 2 and 3 name N, a, the target ordinal, and the graph.
A tuple is a nested Kuratowski pair, high digit first, with the empty
set for its empty tail. The graph must be a bijection and both preserve
and reflect strict order. The only external recursion is on the fixed
number of digits.
-/
namespace OmegaY.PTO.Gap.Thin.GridFormula
open OneY.PairPTO.ACA.Second Formula Function
open Reduct (Mem)
open Graph (pair Pair entry Entry)

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {ρ : ℕ → U} {η : ℕ → U → Prop}

/-- The leading bound is N and the k remaining bounds are a. -/
def word : List ℕ → ℕ → Formula
  | [], x => .all (x+1) (.neg (bel (x+1) x))
  | b::bs, x =>
    let i := x+b+2
    let u := i+1
    .ex i (.ex u (.and (pair x i u)
      (.and (alt (bel i b) (.eq i b)) (word bs u))))

def earlier : ℕ → ℕ → ℕ → Formula
  | 0, x, _ => .neg (.eq x x)
  | k+1, x, y =>
    let i := x+y+1
    let u := i+1
    let j := u+1
    let v := j+1
    .ex i (.ex u (.ex j (.ex v
      (.and (pair x i u) (.and (pair y j v)
        (alt (bel i j) (.and (.eq i j) (earlier k u v))))))))

def bounds (k : ℕ) : List ℕ := 0 :: List.replicate k 1

def clean (k : ℕ) : Formula :=
  .all 4 (.imp (bel 4 3) (.ex 5 (.ex 6 (.and (word (bounds k) 5) (pair 4 5 6)))))

def total (k : ℕ) : Formula :=
  .all 4 (.imp (word (bounds k) 4) (Graph.uniqueAt 3 4))

def exactOrder (k : ℕ) : Formula :=
  .all 4 (.all 5 (.all 6 (.all 7 (.imp (.and (entry 3 4 5) (entry 3 6 7))
    (.and (.imp (.eq 5 7) (.eq 4 6)) (iffF (earlier (k+1) 4 6) (bel 5 7)))))))

def grid (k : ℕ) : Formula :=
  .and (ordSet 0) (.and (ordSet 1) (.and (ordSet 2) (.and (clean k)
    (.and (total k) (.and (Graph.onto 3 2) (exactOrder k))))))

def Word (V : ℕ → U → U → Prop) : List U → U → Prop
  | [], x => ∀ z, ¬ Mem V z x
  | b::bs, x => ∃ i u, Pair V x i u ∧ (Mem V i b ∨ i = b) ∧ Word V bs u

def Earlier (V : ℕ → U → U → Prop) : ℕ → U → U → Prop
  | 0, _, _ => False
  | k+1, x, y => ∃ i u j v, Pair V x i u ∧ Pair V y j v ∧
    (Mem V i j ∨ i = j ∧ Earlier V k u v)

def Vertex (V : ℕ → U → U → Prop) (k : ℕ) (N a x : U) :=
  Word V (N :: List.replicate k a) x

def IsGrid (V : ℕ → U → U → Prop) (k : ℕ) (N a T F : U) :=
  Head.Ord V N ∧ Head.Ord V a ∧ Head.Ord V T ∧
  (∀ z, Mem V z F → ∃ x y, Vertex V k N a x ∧ Pair V z x y) ∧
  (∀ x, Vertex V k N a x → Graph.UniqueAt V F x) ∧
  Graph.Onto V F T ∧
  ∀ x y x' y', Entry V F x y ∧ Entry V F x' y' →
    (y = y' → x = x') ∧ (Earlier V (k+1) x x' ↔ Mem V y y')

theorem word_real (bs : List ℕ) (small : ∀ b ∈ bs, b ≤ 1) (x : ℕ) :
    (word bs x).Real V D ρ η ↔ Word V (bs.map ρ) (ρ x) := by
  induction bs generalizing x ρ with
  | nil => simp only [word,Word,List.map,real_all,Real,bel,Mem,
      update_self,update_of_ne (show x ≠ x+1 by omega)]
  | cons b bs ih =>
    have rest : ∀ i ∈ bs, i ≤ 1 := fun i h => small i (List.mem_cons_of_mem b h)
    have fix (i u : U) :
        bs.map (update (update ρ (x+b+2) i) (x+b+2+1) u) = bs.map ρ := by
      apply List.map_congr_left
      intro j h
      have := rest j h
      rw [update_of_ne (by omega),update_of_ne (by omega)]
    simp (disch := omega) only [word,Word,List.map_cons,Real,Graph.pair_real,
      real_alt,bel,Mem,ih rest,fix,update_self,update_of_ne]

theorem vertex_real (k x : ℕ) :
    (word (bounds k) x).Real V D ρ η ↔ Vertex V k (ρ 0) (ρ 1) (ρ x) := by
  have small : ∀ b ∈ bounds k, b ≤ 1 := by
    intro b hb
    rcases List.mem_cons.mp hb with h|h
    · omega
    · exact le_of_eq (List.eq_of_mem_replicate h)
  rw [word_real _ small]
  simp [Vertex,bounds]

theorem earlier_real (k x y : ℕ) :
    (earlier k x y).Real V D ρ η ↔ Earlier V k (ρ x) (ρ y) := by
  induction k generalizing x y ρ with
  | zero => simp [earlier,Earlier,Real]
  | succ k ih =>
    simp (disch := omega) only [earlier,Earlier,Real,Graph.pair_real,real_alt,
      bel,Mem,ih,update_self,update_of_ne]

theorem grid_real (k : ℕ) :
    (grid k).Real V D ρ η ↔ IsGrid V k (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp (disch := decide) only [grid,IsGrid,clean,total,exactOrder,Real,real_all,real_imp,
    Head.ord_real,Graph.pair_real,Graph.uniqueAt_real,Graph.entry_real,Graph.onto_real,
    vertex_real,earlier_real,real_iffF,bel,Mem,update_self,update_of_ne]


/-- Pure membership syntax, hence no reference to external symbols,
program predicates or a second-order variable. -/
private theorem impM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (.imp p q) := .neg (.both hp (.neg hq))

private theorem allM {p : Formula} (x : ℕ) (hp : Matrix false p) :
    Matrix false (.all x p) := .neg (.exists' x rfl (.neg hp))

private theorem bothM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (Graph.both p q) := .both (impM hp hq) (impM hq hp)

private theorem altM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (alt p q) := .neg (.both (.neg hp) (.neg hq))

private theorem transM (x : ℕ) : Matrix false (transSet x) :=
  allM 10 (impM (.mem _ _) (allM 11 (impM (.mem _ _) (.mem _ _))))

private theorem ordM (x : ℕ) : Matrix false (ordSet x) :=
  .both (transM x) (allM 12 (impM (.mem _ _) (transM 12)))

private theorem doubleM (z x y : ℕ) : Matrix false (Graph.double z x y) :=
  allM _ (bothM (.mem _ _) (impM (.neg (.eq _ _)) (.eq _ _)))

private theorem pairM (z x y : ℕ) : Matrix false (pair z x y) :=
  .exists' _ rfl (.exists' _ rfl (.both (doubleM _ _ _)
    (.both (doubleM _ _ _) (doubleM _ _ _))))

private theorem entryM (f x y : ℕ) : Matrix false (entry f x y) :=
  .exists' _ rfl (.both (.mem _ _) (pairM _ _ _))

private theorem wordM (bs : List ℕ) (x : ℕ) : Matrix false (word bs x) := by
  induction bs generalizing x with
  | nil => exact allM _ (.neg (.mem _ _))
  | cons b bs ih =>
    exact .exists' _ rfl (.exists' _ rfl (.both (pairM _ _ _)
      (.both (altM (.mem _ _) (.eq _ _)) (ih _))))

private theorem earlierM (k x y : ℕ) : Matrix false (earlier k x y) := by
  induction k generalizing x y with
  | zero => exact .neg (.eq _ _)
  | succ k ih =>
    exact .exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
      (.both (pairM _ _ _) (.both (pairM _ _ _)
        (altM (.mem _ _) (.both (.eq _ _) (ih _ _))))))))

theorem grid_matrix (k : ℕ) : Matrix false (grid k) := by
  have cleanM : Matrix false (clean k) :=
    allM 4 (impM (.mem _ _) (.exists' 5 rfl (.exists' 6 rfl
      (.both (wordM _ _) (pairM _ _ _)))))
  have totalM : Matrix false (total k) :=
    allM 4 (impM (wordM _ _) (.exists' _ rfl
      (.both (entryM _ _ _) (allM _ (impM (entryM _ _ _) (.eq _ _))))))
  have ontoM : Matrix false (Graph.onto 3 2) :=
    allM _ (bothM (.mem _ _) (.exists' _ rfl (entryM _ _ _)))
  have orderM : Matrix false (exactOrder k) :=
    allM 4 (allM 5 (allM 6 (allM 7 (impM (.both (entryM _ _ _) (entryM _ _ _))
      (.both (impM (.eq _ _) (.eq _ _)) (bothM (earlierM _ _ _) (.mem _ _)))))))
  exact .both (ordM 0) (.both (ordM 1) (.both (ordM 2)
    (.both cleanM (.both totalM (.both ontoM orderM)))))

theorem grid_first (k : ℕ) : (grid k).firstOrder := (grid_matrix k).first


theorem word_free (bs : List ℕ) (x j : ℕ) (h : (word bs x).free false j) :
    j = x ∨ j ∈ bs := by
  induction bs generalizing x with
  | nil =>
    simp only [word,bel,Formula.all,free,true_and,forall_const] at h
    exact .inl (by omega)
  | cons b bs ih =>
    simp only [word,alt,bel,free,true_and,forall_const] at h
    rw [List.mem_cons]
    rcases h with ⟨m,l,h|h|h⟩
    · have := Graph.pair_free _ _ _ _ h
      omega
    · omega
    · rcases ih _ h with q|q
      · omega
      · exact .inr (.inr q)

theorem earlier_free (k x y j : ℕ) (h : (earlier k x y).free false j) :
    j = x ∨ j = y := by
  induction k generalizing x y with
  | zero => simp only [earlier,free] at h; omega
  | succ k ih =>
    simp only [earlier,alt,bel,free,true_and,forall_const] at h
    rcases h with ⟨_,_,_,_,h|h|h|h|h⟩
    · have := Graph.pair_free _ _ _ _ h
      omega
    · have := Graph.pair_free _ _ _ _ h
      omega
    · omega
    · omega
    · have := ih _ _ h
      omega

private theorem ord_free (x j : ℕ) (h : (ordSet x).free false j) : j = x := by
  simp only [ordSet,transSet,Formula.all,Formula.imp,bel,free,true_and,forall_const] at h
  omega

private theorem unique_free (f x j : ℕ) (h : (Graph.uniqueAt f x).free false j) :
    j = f ∨ j = x := by
  simp only [Graph.uniqueAt,Formula.all,Formula.imp,free,true_and,forall_const] at h
  rcases h with ⟨_,h|⟨_,h|h⟩⟩
  · have := Graph.entry_free _ _ _ _ h
    omega
  · have := Graph.entry_free _ _ _ _ h
    omega
  · omega

private theorem vertex_free (k x j : ℕ) (h : (word (bounds k) x).free false j) :
    j = x ∨ j = 0 ∨ j = 1 := by
  rcases word_free _ _ _ h with q|q
  · exact .inl q
  · exact .inr ((List.mem_cons.mp q).imp_right List.eq_of_mem_replicate)

theorem grid_free (k j : ℕ) (h : (grid k).free false j) : j < 4 := by
  simp only [grid,free] at h
  rcases h with h|h|h|h|h|h|h
  · have := ord_free _ _ h; omega
  · have := ord_free _ _ h; omega
  · have := ord_free _ _ h; omega
  · simp only [clean,Formula.all,Formula.imp,bel,free,true_and,forall_const] at h
    rcases h with ⟨_,h|⟨_,_,h|h⟩⟩
    · omega
    · have := vertex_free _ _ _ h; omega
    · have := Graph.pair_free _ _ _ _ h; omega
  · simp only [total,Formula.all,Formula.imp,free,forall_const] at h
    rcases h with ⟨_,h|h⟩
    · have := vertex_free _ _ _ h; omega
    · have := unique_free _ _ _ h; omega
  · have := Graph.onto_free _ _ _ h; omega
  · simp only [exactOrder,Formula.all,Formula.imp,iffF,bel,free,true_and,forall_const] at h
    rcases h with ⟨_,_,_,_,(h|h)|h|((h|h)|(h|h))⟩
    · have := Graph.entry_free _ _ _ _ h; omega
    · have := Graph.entry_free _ _ _ _ h; omega
    · omega
    · have := earlier_free _ _ _ _ h; omega
    · omega
    · omega
    · have := earlier_free _ _ _ _ h; omega

/-- The actual bijection of the internally represented sets, with its
graph exactly F. No well-foundedness or countability is required. -/
theorem IsGrid.asEquiv {N a T F : U} {k : ℕ} (g : IsGrid V k N a T F) :
    ∃ f : {x // Vertex V k N a x} ≃ {y // Mem V y T},
      (∀ x y, Entry V F x.val y ↔ (f x).val = y) ∧
      ∀ x z, Earlier V (k+1) x.val z.val ↔ Mem V (f x).val (f z).val := by
  obtain ⟨_,_,_,domain,total,onto,ord⟩ := g
  have value (x : {x // Vertex V k N a x}) :
      ∃ y : {y // Mem V y T}, Entry V F x.val y.val := by
    obtain ⟨y,hit,_⟩ := total x.val x.property
    exact ⟨⟨y,(onto y).mpr ⟨_,hit⟩⟩,hit⟩
  choose f hit using value
  have once (x : {x // Vertex V k N a x}) {y z} (p : Entry V F x.val y)
      (q : Entry V F x.val z) : y = z := by
    obtain ⟨_,_,only⟩ := total _ x.property
    exact (only _ p).trans (only _ q).symm
  have inj : Function.Injective f := fun x z e =>
    Subtype.ext ((ord _ _ _ _ ⟨hit x,hit z⟩).1 (congrArg Subtype.val e))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,atX⟩ := (onto y.val).mp y.property
    have valid : Vertex V k N a x := by
      obtain ⟨z,h,p⟩ := atX
      obtain ⟨u,_,hu,q⟩ := domain z h
      exact p.fst q ▸ hu
    let w : {x // Vertex V k N a x} := ⟨x,valid⟩
    exact ⟨w,Subtype.ext (once w (hit w) atX)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun x y =>
    ⟨once x (hit x),fun e => e ▸ hit x⟩,fun x z => (ord _ _ _ _ ⟨hit x,hit z⟩).2⟩

#print axioms grid_matrix
#print axioms grid_real
#print axioms grid_free
#print axioms IsGrid.asEquiv
end OmegaY.PTO.Gap.Thin.GridFormula
