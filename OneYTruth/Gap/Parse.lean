import OneYTruth.Gap.Numerals

/-!
# An internal parser using a set of nodes

A formula is a pair of an arity with a tagged payload. Its certificate
is a set containing the formula and closed under its immediate children.
The arities are internal finite ordinals. Only the five tag numbers are
standard numerals. Existential quantification binds the last position.
-/
namespace OmegaY.PTO.Gap.Thin.Parse
open OneY.PairPTO.ACA.Second Reduct Formula Function
open Check (numeral NatAt succOf Succ)
open Graph (pair Pair)

variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def finiteOrd (n : ℕ) : Formula :=
  let w := n+13
  .all w (.imp (inductiveSet w) (bel n w))

def node (f n t p : ℕ) : Formula :=
  let b := f+n+p+1
  let c := b+1
  .ex b (.ex c (.and (pair f n b) (.and (pair b c p) (numeral t c))))

def arity (f n : ℕ) : Formula :=
  .ex (f+n+1) (pair f n (f+n+1))

def leaf (n p : ℕ) : Formula :=
  let i := n+p+1
  let j := i+1
  .ex i (.ex j (.and (pair p i j) (.and (bel i n) (bel j n))))

def child (d n p : ℕ) : Formula := .and (bel p d) (arity p n)

def fork (d n p : ℕ) : Formula :=
  let i := d+n+p+1
  let j := i+1
  .ex i (.ex j (.and (pair p i j) (.and (child d n i) (child d n j))))

def quant (d n p : ℕ) : Formula :=
  let m := d+n+p+1
  .ex m (.and (succOf n m) (child d m p))

def shape (d f n p : ℕ) : Formula :=
  alt (.and (alt (node f n 0 p) (node f n 1 p)) (leaf n p))
    (alt (.and (node f n 2 p) (child d n p))
      (alt (.and (node f n 3 p) (fork d n p)) (.and (node f n 4 p) (quant d n p))))

def valid (d f : ℕ) : Formula :=
  let n := d+f+1
  let p := n+1
  .ex n (.ex p (.and (finiteOrd n) (shape d f n p)))

def well (f n : ℕ) : Formula :=
  let d := f+n+1
  let a := d+1
  .and (arity f n) (.ex d (.and (bel f d) (.all a (.imp (bel a d) (valid d a)))))

section Semantics
variable (V)

def FiniteOrd (n : U) := ∀ w, Head.Inductive V w → Mem V n w
def Node (f n : U) (t : ℕ) (p : U) :=
  ∃ b c, Pair V f n b ∧ Pair V b c p ∧ NatAt V t c
def Arity (f n : U) := ∃ b, Pair V f n b
def Leaf (n p : U) := ∃ i j, Pair V p i j ∧ Mem V i n ∧ Mem V j n
def Child (d n p : U) := Mem V p d ∧ Arity V p n
def Fork (d n p : U) := ∃ i j, Pair V p i j ∧ Child V d n i ∧ Child V d n j
def Quant (d n p : U) := ∃ m, Succ V n m ∧ Child V d m p

def Shape (d f n p : U) :=
  ((Node V f n 0 p ∨ Node V f n 1 p) ∧ Leaf V n p) ∨
  (Node V f n 2 p ∧ Child V d n p) ∨
  (Node V f n 3 p ∧ Fork V d n p) ∨
  (Node V f n 4 p ∧ Quant V d n p)

def Good (d f : U) := ∃ n p, FiniteOrd V n ∧ Shape V d f n p
def Well (f n : U) :=
  Arity V f n ∧ ∃ d, Mem V f d ∧ ∀ a, Mem V a d → Good V d a

end Semantics

theorem finiteOrd_real (n : ℕ) :
    (finiteOrd n).Real V D σ ζ ↔ FiniteOrd V (σ n) := by
  simp (disch := omega) only [finiteOrd,FiniteOrd,real_all,real_imp,Head.inductive_real,
    Real,bel,Mem,update_self,update_of_ne]

theorem node_real (f n t p : ℕ) :
    (node f n t p).Real V D σ ζ ↔ Node V (σ f) (σ n) t (σ p) := by
  simp (disch := omega) only [node,Node,Real,Graph.pair_real,Check.numeral_real,
    update_self,update_of_ne]

theorem arity_real (f n : ℕ) :
    (arity f n).Real V D σ ζ ↔ Arity V (σ f) (σ n) := by
  simp (disch := omega) only [arity,Arity,Real,Graph.pair_real,update_self,update_of_ne]

theorem leaf_real (n p : ℕ) :
    (leaf n p).Real V D σ ζ ↔ Leaf V (σ n) (σ p) := by
  simp (disch := omega) only [leaf,Leaf,Real,Graph.pair_real,bel,Mem,update_self,update_of_ne]

theorem child_real (d n p : ℕ) :
    (child d n p).Real V D σ ζ ↔ Child V (σ d) (σ n) (σ p) :=
  and_congr Iff.rfl (arity_real _ _)

theorem fork_real (d n p : ℕ) :
    (fork d n p).Real V D σ ζ ↔ Fork V (σ d) (σ n) (σ p) := by
  simp (disch := omega) only [fork,Fork,Real,Graph.pair_real,child_real,update_self,update_of_ne]

theorem quant_real (d n p : ℕ) :
    (quant d n p).Real V D σ ζ ↔ Quant V (σ d) (σ n) (σ p) := by
  simp (disch := omega) only [quant,Quant,Real,Check.succ_real,child_real,update_self,update_of_ne]

theorem shape_real (d f n p : ℕ) :
    (shape d f n p).Real V D σ ζ ↔ Shape V (σ d) (σ f) (σ n) (σ p) := by
  simp only [shape,Shape,real_alt,Real,node_real,leaf_real,child_real,fork_real,quant_real]

theorem valid_real (d f : ℕ) :
    (valid d f).Real V D σ ζ ↔ Good V (σ d) (σ f) := by
  simp (disch := omega) only [valid,Good,Real,finiteOrd_real,shape_real,update_self,update_of_ne]

theorem well_real (f n : ℕ) :
    (well f n).Real V D σ ζ ↔ Well V (σ f) (σ n) := by
  simp (disch := omega) only [well,Well,Real,arity_real,valid_real,real_all,real_imp,
    bel,Mem,update_self,update_of_ne]


private theorem impM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (.imp p q) := .neg (.both hp (.neg hq))

private theorem allM {p : Formula} (x : ℕ) (hp : Matrix false p) :
    Matrix false (.all x p) := .neg (.exists' x rfl (.neg hp))

private theorem iffM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (iffF p q) := .both (impM hp hq) (impM hq hp)

private theorem altM {p q : Formula} (hp : Matrix false p) (hq : Matrix false q) :
    Matrix false (alt p q) := .neg (.both (.neg hp) (.neg hq))

private theorem doubleM (z x y : ℕ) : Matrix false (Graph.double z x y) :=
  allM _ (iffM (.mem _ _) (impM (.neg (.eq _ _)) (.eq _ _)))

theorem pair_matrix (z x y : ℕ) : Matrix false (pair z x y) :=
  .exists' _ rfl (.exists' _ rfl (.both (doubleM _ _ _)
    (.both (doubleM _ _ _) (doubleM _ _ _))))

theorem succ_matrix (x y : ℕ) : Matrix false (succOf x y) :=
  allM _ (iffM (.mem _ _) (altM (.mem _ _) (.eq _ _)))

theorem numeral_matrix (n x : ℕ) : Matrix false (numeral n x) := by
  induction n generalizing x with
  | zero => exact allM _ (.neg (.mem _ _))
  | succ n ih => exact .exists' _ rfl (.both (ih _) (succ_matrix _ _))

theorem inductive_matrix (w : ℕ) : Matrix false (inductiveSet w) :=
  .both (.exists' _ rfl (.both (.mem _ _) (allM _ (.neg (.mem _ _)))))
    (allM _ (impM (.mem _ _) (.exists' _ rfl (.both (.mem _ _) (allM 12 (iffM (.mem _ _) (altM (.mem _ _) (.eq _ _))))))))

theorem finiteOrd_matrix (n : ℕ) : Matrix false (finiteOrd n) :=
  allM _ (impM (inductive_matrix _) (.mem _ _))

theorem node_matrix (f n t p : ℕ) : Matrix false (node f n t p) :=
  .exists' _ rfl (.exists' _ rfl (.both (pair_matrix _ _ _)
    (.both (pair_matrix _ _ _) (numeral_matrix _ _))))

theorem arity_matrix (f n : ℕ) : Matrix false (arity f n) :=
  .exists' _ rfl (pair_matrix _ _ _)

theorem leaf_matrix (n p : ℕ) : Matrix false (leaf n p) :=
  .exists' _ rfl (.exists' _ rfl (.both (pair_matrix _ _ _)
    (.both (.mem _ _) (.mem _ _))))

theorem child_matrix (d n p : ℕ) : Matrix false (child d n p) :=
  .both (.mem _ _) (arity_matrix _ _)

theorem fork_matrix (d n p : ℕ) : Matrix false (fork d n p) :=
  .exists' _ rfl (.exists' _ rfl (.both (pair_matrix _ _ _)
    (.both (child_matrix _ _ _) (child_matrix _ _ _))))

theorem quant_matrix (d n p : ℕ) : Matrix false (quant d n p) :=
  .exists' _ rfl (.both (succ_matrix _ _) (child_matrix _ _ _))

theorem shape_matrix (d f n p : ℕ) : Matrix false (shape d f n p) :=
  altM (.both (altM (node_matrix _ _ _ _) (node_matrix _ _ _ _)) (leaf_matrix _ _))
    (altM (.both (node_matrix _ _ _ _) (child_matrix _ _ _))
      (altM (.both (node_matrix _ _ _ _) (fork_matrix _ _ _))
        (.both (node_matrix _ _ _ _) (quant_matrix _ _ _))))

theorem valid_matrix (d f : ℕ) : Matrix false (valid d f) :=
  .exists' _ rfl (.exists' _ rfl (.both (finiteOrd_matrix _) (shape_matrix _ _ _ _)))

theorem well_matrix (f n : ℕ) : Matrix false (well f n) :=
  .both (arity_matrix _ _) (.exists' _ rfl (.both (.mem _ _)
    (allM _ (impM (.mem _ _) (valid_matrix _ _)))))


theorem succ_slots (x y i : ℕ) (h : (succOf x y).free false i) : i = x ∨ i = y := by
  simp only [succOf,Formula.all,Formula.imp,iffF,alt,bel,free,true_and,forall_const] at h
  omega

theorem numeral_slots (n x i : ℕ) (h : (numeral n x).free false i) : i = x := by
  induction n generalizing x with
  | zero =>
    simp only [numeral,Formula.all,bel,free,true_and,forall_const] at h
    omega
  | succ n ih =>
    simp only [numeral,free,forall_const] at h
    rcases h with ⟨_,h|h⟩
    · have := ih _ h
      omega
    · have := succ_slots _ _ _ h
      omega

theorem finiteOrd_slots (n i : ℕ) (h : (finiteOrd n).free false i) : i = n := by
  simp only [finiteOrd,inductiveSet,bounded,Formula.all,Formula.imp,iffF,alt,
    bel,free,true_and,forall_const] at h
  omega

theorem node_slots (f n t p i : ℕ) (h : (node f n t p).free false i) :
    i = f ∨ i = n ∨ i = p := by
  simp only [node,free,forall_const] at h
  rcases h with ⟨_,_,h|h|h⟩
  · have := Graph.pair_free _ _ _ _ h; omega
  · have := Graph.pair_free _ _ _ _ h; omega
  · have := numeral_slots _ _ _ h; omega

theorem arity_slots (f n i : ℕ) (h : (arity f n).free false i) : i = f ∨ i = n := by
  simp only [arity,free,forall_const] at h
  have := Graph.pair_free _ _ _ _ h.2
  omega

theorem leaf_slots (n p i : ℕ) (h : (leaf n p).free false i) : i = n ∨ i = p := by
  simp only [leaf,bel,free,true_and,forall_const] at h
  rcases h with ⟨_,_,h|h⟩
  · have := Graph.pair_free _ _ _ _ h; omega
  · omega

theorem child_slots (d n p i : ℕ) (h : (child d n p).free false i) :
    i = d ∨ i = n ∨ i = p := by
  simp only [child,bel,free,true_and] at h
  rcases h with h|h
  · omega
  · have := arity_slots _ _ _ h; omega

theorem fork_slots (d n p i : ℕ) (h : (fork d n p).free false i) :
    i = d ∨ i = n ∨ i = p := by
  simp only [fork,free,forall_const] at h
  rcases h with ⟨_,_,h|h|h⟩
  · have := Graph.pair_free _ _ _ _ h; omega
  · have := child_slots _ _ _ _ h; omega
  · have := child_slots _ _ _ _ h; omega

theorem quant_slots (d n p i : ℕ) (h : (quant d n p).free false i) :
    i = d ∨ i = n ∨ i = p := by
  simp only [quant,free,forall_const] at h
  rcases h with ⟨_,h|h⟩
  · have := succ_slots _ _ _ h; omega
  · have := child_slots _ _ _ _ h; omega

theorem shape_slots (d f n p i : ℕ) (h : (shape d f n p).free false i) :
    i = d ∨ i = f ∨ i = n ∨ i = p := by
  simp only [shape,alt,free] at h
  rcases h with ((h|h)|h)|(h|h)|(h|h)|(h|h)
  · have := node_slots _ _ _ _ _ h; omega
  · have := node_slots _ _ _ _ _ h; omega
  · have := leaf_slots _ _ _ h; omega
  · have := node_slots _ _ _ _ _ h; omega
  · have := child_slots _ _ _ _ h; omega
  · have := node_slots _ _ _ _ _ h; omega
  · have := fork_slots _ _ _ _ h; omega
  · have := node_slots _ _ _ _ _ h; omega
  · have := quant_slots _ _ _ _ h; omega

theorem valid_slots (d f i : ℕ) (h : (valid d f).free false i) : i = d ∨ i = f := by
  simp only [valid,free,forall_const] at h
  rcases h with ⟨_,_,h|h⟩
  · have := finiteOrd_slots _ _ h; omega
  · have := shape_slots _ _ _ _ _ h; omega

theorem well_slots (f n i : ℕ) (h : (well f n).free false i) : i = f ∨ i = n := by
  simp only [well,bel,Formula.all,Formula.imp,free,true_and,forall_const] at h
  rcases h with h|⟨_,h|⟨_,h|h⟩⟩
  · exact arity_slots _ _ _ h
  · omega
  · omega
  · have := valid_slots _ _ _ h; omega

theorem finite_iff (h : HeadData V) (x : U) : FiniteOrd V x ↔ NatObj V x :=
  ⟨fun l => (h.numbers x).mpr (l _ h.least.1),
    fun m w ind => h.least.2 w ind x ((h.numbers x).mp m)⟩

theorem Shape.arity {d f n p : U} (h : Shape V d f n p) : Arity V f n := by
  rcases h with ⟨h|h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;>
    obtain ⟨b,_,a,_⟩ := h <;> exact ⟨b,a⟩

theorem Well.root {f n : U} (h : Well V f n) :
    FiniteOrd V n ∧ ∃ d p, Shape V d f n p ∧ ∀ a, Mem V a d → Good V d a := by
  obtain ⟨⟨_,root⟩,d,m,all⟩ := h
  obtain ⟨n',p,l,q⟩ := all f m
  obtain ⟨_,r⟩ := q.arity
  obtain rfl := root.fst r
  exact ⟨l,d,p,q,all⟩

theorem Child.well {d f n : U} (h : Child V d n f) (all : ∀ a, Mem V a d → Good V d a) :
    Well V f n := ⟨h.2,d,h.1,all⟩

#print axioms well_matrix
#print axioms well_real
#print axioms well_slots
#print axioms Well.root
end OmegaY.PTO.Gap.Thin.Parse
