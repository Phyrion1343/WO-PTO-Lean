import OneYTruth.Gap.Prices

/-!
# Priced continuation conversions for recursive bodies (§§4.1–4.2)

Every argument of a value call, including a result continuation, is packed
with a proof that its price is below that of the receiver. This file gives
typed closure terms. It does not allocate their environments on a heap.
-/
namespace OmegaY.PTO.Gap.Continuations
open Prices
variable {P R : Type} [LinearOrder P]

/-- Evidence of type A at price a can be delivered to a port at price b. -/
structure Input (a b : P) (A : Type) where
  data : A
  lt : a < b

structure Pair (P : Type) [LinearOrder P] where
  v : P
  k : P
  cont : v < k

/-- A continuation receives its result through the same checked interface. -/
abbrev Kont (R : Type) (a : Pair P) (A : Type) := Input a.v a.k A → R

def send {a : Pair P} {A : Type} (k : Kont R a A) (x : A) : R := k ⟨x,a.cont⟩

/-- A function value implemented in continuation-passing style. -/
abbrev Arrow (R : Type) (f a b : Pair P) (A B : Type) :=
  Input a.v f.v A → Input b.k f.v (Kont R b B) → R

abbrev All (R : Type) (f : Pair P) {I : Type} (a : I → Pair P) (A : I → Type) :=
  (i : I) → Input (a i).k f.v (Kont R (a i) (A i)) → R

structure Accepts (f a b : Pair P) : Prop where
  arg : a.v < f.v
  ret : b.k < f.v

def applyFn {f a b : Pair P} {A B : Type} (legal : Accepts f a b)
    (v : Arrow R f a b A B) (x : A) (k : Kont R b B) : R :=
  v ⟨x,legal.arg⟩ ⟨k,legal.ret⟩

/-- The two conversions are actual continuation terms, not implications
between semantic truth values. R can be any answer type. -/
structure Both (R : Type) (a b : Pair P) (A B : Type) where
  out : A → Kont R b B → R
  back : B → Kont R a A → R

namespace Both
variable {A B C D : Type} {a b c d f g : Pair P}

def same (R : Type) (a b : Pair P) (A : Type) : Both R a b A A :=
  ⟨fun x k => send k x,fun y k => send k y⟩

def reverse (h : Both R a b A B) : Both R b a B A := ⟨h.back,h.out⟩

def chain (h : Both R a b A B) (s : Both R b c B C) : Both R a c A C :=
  ⟨fun x k => h.out x (fun y => s.out y.data k),
   fun z k => s.back z (fun y => h.back y.data k)⟩

/-- The argument is converted backwards and the result forwards. -/
def arrow (ab : Both R a b A B) (cd : Both R c d C D)
    (left : Accepts f a c) (right : Accepts g b d) :
    Both R f g (Arrow R f a c A C) (Arrow R g b d B D) where
  out v k := send k (fun y ret => ab.back y.data (fun x =>
    applyFn left v x.data (fun z => cd.out z.data ret.data)))
  back v k := send k (fun x ret => ab.out x.data (fun y =>
    applyFn right v y.data (fun z => cd.back z.data ret.data)))

/-- Both calls instantiate the same binder. Its value may be a number,
a real name or an ordinal name and may be larger than the hidden stage. -/
def universal {I : Type} {a b : I → Pair P} {A B : I → Type}
    (body : ∀ i, Both R (a i) (b i) (A i) (B i))
    (left : ∀ i, (a i).k < f.v) (right : ∀ i, (b i).k < g.v) :
    Both R f g (All R f a A) (All R g b B) where
  out v k := send k (fun i ret =>
    v i ⟨fun x => (body i).out x.data ret.data,left i⟩)
  back v k := send k (fun i ret =>
    v i ⟨fun y => (body i).back y.data ret.data,right i⟩)

/-- An opaque J exposes a single elimination at the private body.
No semantic solution of the recursive equation is required. -/
abbrev Sealed (R : Type) (f a : Pair P) (A : Type) :=
  Input a.k f.v (Kont R a A) → R

def pack (R : Type) (A : Type) (room : a.k < f.v) : Both R a f A (Sealed R f a A) where
  out x k := send k (fun ret => send ret.data x)
  back v k := v ⟨k,room⟩

theorem unseal_pack (x : A) (room : a.k < f.v) (k : Kont R a A) :
    (pack R A room).out x (fun j => (pack R A room).back j.data k) = send k x := rfl

end Both

abbrev Bottom (R : Type) := Unit → R

/-- Public history atoms encode (test ∧ J) as ((test → J → ⊥) → ⊥). -/
abbrev Conj (R : Type) (f g h a b z : Pair P) (A B : Type) :=
  Arrow R f g z (Arrow R g a h A (Arrow R h b z B (Bottom R))) (Bottom R)

structure AndCalls (f g h a b z : Pair P) : Prop where
  outer : Accepts f g z
  inner : Accepts g a h
  last : Accepts h b z

namespace AndCalls
variable {A B : Type} {f g h a b z : Pair P}

def pair (e : AndCalls f g h a b z) (x : A) (y : B) :
    Conj R f g h a b z A B :=
  fun reply k => applyFn e.inner reply.data x
    (fun r => applyFn e.last r.data y k.data)

/-- The final continuation is a bottom eliminator: run the received
empty-argument closure rather than postulating an answer constant. -/
def split (e : AndCalls f g h a b z) (v : Conj R f g h a b z A B)
    (consume : A → B → R) : R :=
  applyFn e.outer v (fun x k =>
    send k.data (fun y _ => consume x.data y.data)) (fun u => u.data ())

theorem split_pair (e : AndCalls f g h a b z) (x : A) (y : B) (done : A → B → R) :
    e.split (e.pair x y) done = done x y := rfl

def past (R : Type) (B : Type) (e : AndCalls f g h a b z) {s : Pair P} :
    Both R s f B (Conj R f g h a b z Unit B) where
  out v k := send k (e.pair () v)
  back u k := e.split u (fun _ v => send k v)

def blocked (R : Type) (B : Type) (e : AndCalls f g h a b z) {s : Pair P} :
    Both R s f (Bottom R) (Conj R f g h a b z (Bottom R) B) where
  out v _ := v ()
  back u k := e.split u (fun bad _ => send k bad)

end AndCalls

/-- A choice is encoded by (A → ⊥) → (B → ⊥) → ⊥. -/
abbrev Disj (R : Type) (f l g h a b z : Pair P) (A B : Type) :=
  Arrow R f l g (Arrow R l a z A (Bottom R))
    (Arrow R g h z (Arrow R h b z B (Bottom R)) (Bottom R))

structure OrCalls (f l g h a b z : Pair P) : Prop where
  outer : Accepts f l g
  negLeft : Accepts l a z
  inner : Accepts g h z
  negRight : Accepts h b z

namespace OrCalls
variable {A B : Type} {f l g h a b z : Pair P}

def inl (e : OrCalls f l g h a b z) (x : A) : Disj R f l g h a b z A B :=
  fun left k => send k.data (fun _ ret => applyFn e.negLeft left.data x ret.data)

def inr (e : OrCalls f l g h a b z) (y : B) : Disj R f l g h a b z A B :=
  fun _ k => send k.data (fun right ret => applyFn e.negRight right.data y ret.data)

def eliminate (e : OrCalls f l g h a b z) (v : Disj R f l g h a b z A B)
    (left : A → R) (right : B → R) : R :=
  applyFn e.outer v (fun x _ => left x.data) (fun t =>
    applyFn e.inner t.data (fun y _ => right y.data) (fun k => k.data ()))

theorem cases_inl (e : OrCalls f l g h a b z) (x : A) (left : A → R) (right : B → R) :
    e.eliminate (e.inl x) left right = left x := rfl

theorem cases_inr (e : OrCalls f l g h a b z) (y : B) (left : A → R) (right : B → R) :
    e.eliminate (e.inr y) left right = right y := rfl

end OrCalls

namespace Both
variable {A B C D : Type} {f g h a b c d z l f' g' h' l' z' : Pair P}

def conj (ac : Both R a c A C) (bd : Both R b d B D)
    (src : AndCalls f g h a b z) (dst : AndCalls f' g' h' c d z') :
    Both R f f' (Conj R f g h a b z A B) (Conj R f' g' h' c d z' C D) :=
  let zero := same R z z' (Bottom R)
  let tail := bd.arrow zero src.last dst.last
  (ac.arrow tail src.inner dst.inner).arrow zero src.outer dst.outer

def disj (ac : Both R a c A C) (bd : Both R b d B D)
    (src : OrCalls f l g h a b z) (dst : OrCalls f' l' g' h' c d z') :
    Both R f f' (Disj R f l g h a b z A B) (Disj R f' l' g' h' c d z' C D) :=
  let zero := same R z z' (Bottom R)
  let negA := ac.arrow zero src.negLeft dst.negLeft
  let negB := bd.arrow zero src.negRight dst.negRight
  negA.arrow (negB.arrow zero src.inner dst.inner) src.outer dst.outer

end Both

variable {K r D m : ℕ} {U O X : Type} [LinearOrder O] [LinearOrder X] {p : X}

def conjunction (a b : Form K r U) : Form K r U :=
  .imp (.imp a (.imp b .atom)) .atom

def disjunction (a b : Form K r U) : Form K r U :=
  .imp (.imp a .atom) (.imp (.imp b .atom) .atom)

/-- The public language spells out the guard of a past query.
Earlier relation symbols do not need that extra guard. -/
def expose (j : Fin r) : Form K r U → Form K r U
  | .atom => .atom
  | .pred i u =>
    if i = j then conjunction .atom (.pred i u) else .pred i u
  | .imp a b => .imp (expose j a) (expose j b)
  | .univ b => .univ (expose j b)

/-- No later recursive symbol occurs in the definition body. -/
def earlierSymbols (j : Fin r) : Form K r U → Prop
  | .atom => True
  | .pred i _ => i ≤ j
  | .imp a b => earlierSymbols j a ∧ earlierSymbols j b
  | .univ b => earlierSymbols j b

theorem depth_bound (j : Fin r) (F : Form K r U) :
    (expose j F).depth ≤ F.depth + 3 := by
  induction F with
  | atom => simp [expose,Form.depth]
  | pred i u =>
    unfold expose
    split <;> simp [conjunction,Form.depth]
  | imp a b l h =>
    simp only [expose,Form.depth]
    omega
  | univ b h =>
    simp only [expose,Form.depth]
    omega

/-- A description stores the two alternatives with their precise
schedules. Its construction below follows the input syntax. -/
structure Code (R : Type) (a b : Pair P) where
  privateTy : Type
  publicTy : Type
  actions : Both R a b privateTy publicTy

namespace Code
variable {a b c d f g : Pair P}

def arrow (left : Code R a b) (right : Code R c d)
    (l : Accepts f a c) (r : Accepts g b d) : Code R f g :=
  ⟨_,_,left.actions.arrow right.actions l r⟩

def all {I : Type} {a b : I → Pair P} (body : ∀ i, Code R (a i) (b i))
    (left : ∀ i, (a i).k < f.v) (right : ∀ i, (b i).k < g.v) : Code R f g :=
  ⟨_,_,Both.universal (A := fun i => (body i).privateTy) (B := fun i => (body i).publicTy)
    (fun i => (body i).actions) left right⟩

def atom (R : Type) (A : Type) (a b : Pair P) (_same : a = b) : Code R a b :=
  ⟨A,A,Both.same _ _ _ _⟩

def guarded (R B : Type) (test : Prop) [Decidable test]
    {h z : Pair P} (calls : AndCalls f g h a b z)
    (_slots : c = if test then b else a) : Code R c f :=
  if test then ⟨_,_,calls.past R B⟩ else ⟨_,_,calls.blocked R B⟩

end Code

variable (G : Grid K r D m O X p)

/-- Public static prices do not clamp at the private grid depth. -/
theorem public_cont (ρ : U → O) (F : Form K r U) :
    G.price .ordinary ρ F false < G.price .ordinary ρ F true := by
  cases F with
  | atom => exact G.fixed_lt _ (by decide)
  | pred i u => exact G.cont .ordinary ρ (.pred i u) (Nat.zero_le _)
  | imp | univ => exact G.fixed_lt _ (by simp [Grid.tick])

noncomputable def ordinary (ρ : U → O) (F : Form K r U) : Pair (Price K X) :=
  ⟨_,_,public_cont G ρ F⟩

noncomputable def hidden (M : Mode K r O) (ρ : U → O) (F : Form K r U) (h : F.depth ≤ D) :
    Pair (Price K X) := ⟨_,_,G.cont M ρ F h⟩

theorem public_below (ρ : U → O) (F : Form K r U) (a : ℕ) (c : Bool) (l : F.depth < a) :
    G.price .ordinary ρ F c < G.compound .ordinary a false := by
  have z := Grid.tick_le c
  have zero : Grid.tick false = 0 := rfl
  cases F with
  | atom => exact G.atom_lt .ordinary _ _
  | pred i u => exact G.ordinary_query _ _ _ _
  | imp | univ =>
    simp only [Form.depth] at l
    exact G.fixed_lt _ (by omega)

theorem public_arrow (ρ : U → O) (F H : Form K r U) :
    Accepts (ordinary G ρ (.imp F H)) (ordinary G ρ F) (ordinary G ρ H) :=
  ⟨public_below G ρ F _ false (Nat.lt_succ_of_le (le_max_left _ H.depth)),
   public_below G ρ H _ true (Nat.lt_succ_of_le (le_max_right F.depth _))⟩

theorem public_all (ρ σ : U → O) (F : Form K r U) :
    (ordinary G σ F).k < (ordinary G ρ (.univ F)).v :=
  public_below G σ F _ true (Nat.lt_succ_self _)

theorem public_pair (ρ : U → O) (A B : Form K r U) :
    AndCalls (ordinary G ρ (conjunction A B)) (ordinary G ρ (.imp A (.imp B .atom)))
      (ordinary G ρ (.imp B .atom)) (ordinary G ρ A) (ordinary G ρ B) (ordinary G ρ .atom) :=
  ⟨public_arrow G ρ _ _,public_arrow G ρ _ _,public_arrow G ρ _ _⟩

theorem public_choice (ρ : U → O) (A B : Form K r U) :
    OrCalls (ordinary G ρ (disjunction A B)) (ordinary G ρ (.imp A .atom))
      (ordinary G ρ (.imp (.imp B .atom) .atom)) (ordinary G ρ (.imp B .atom))
      (ordinary G ρ A) (ordinary G ρ B) (ordinary G ρ .atom) :=
  ⟨public_arrow G ρ _ _,public_arrow G ρ _ _,public_arrow G ρ _ _,public_arrow G ρ _ _⟩

theorem earlier_slots (σ : U → O) (j : Fin r) (t : Fin (K+1) → O) (legal : Monotone t)
    (i : Fin r) (u : Fin (K+1) → U) (early : i < j) :
    hidden G (.body j t legal) σ (.pred i u) (Nat.zero_le _) =
      ordinary G σ (.pred i u) := by
  simp [hidden, ordinary, Grid.price, Grid.query, Mode.allowed,early]

open scoped Classical in
theorem past_slots (σ : U → O) (j : Fin r) (t : Fin (K+1) → O) (legal : Monotone t)
    (u : Fin (K+1) → U) :
    hidden G (.body j t legal) σ (.pred j u) (Nat.zero_le _) =
      if Monotone (σ ∘ u) ∧ toLex (σ ∘ u) < toLex t
        then ordinary G σ (.pred j u)
        else ordinary G σ .atom := by
  split
  next yes =>
    simp [hidden, ordinary, Grid.price, Grid.query, Mode.allowed,yes.1,yes.2]
  next no =>
    simp [hidden, ordinary, Grid.price, Grid.query, Mode.allowed,no]

/-- Separate semantic information retained at each syntax node.
Atomic proposition types and predicate names may vary from occurrence
to occurrence. A quantified value updates the valuation of the entire
subtree. F carries only the pricing information. -/
def Data (E : Type) : Form K r U → Type 1
  | .atom => E → Type
  | .pred _ _ => E → Type
  | .imp a b => Data E a × Data E b
  | .univ a => (Σ I : Type, E → I → E) × Data E a

variable {E : Type} (R : Type) (ρ : E → U → O) (j : Fin r)
    (t : Fin (K+1) → O) (legal : Monotone t)

open scoped Classical in
noncomputable def actual (R : Type) (A : Type) (u : Fin (K+1) → O) : Type :=
  if Monotone u then A else Bottom R

/-- The public stage test is decidable after names are supplied.
Only the private past placeholder is denied on a late but legal stage.
The J in the public conjunction retains its own ordinary interpretation. -/
noncomputable def compile (F : Form K r U) (data : Data E F) (e : E)
    (valid : earlierSymbols j F) (fit : F.depth ≤ D) :
    Code R (hidden G (.body j t legal) (ρ e) F fit) (ordinary G (ρ e) (expose j F)) := by
  classical
  induction F generalizing e with
  | atom =>
    exact Code.atom R (data e) _ _ rfl
  | pred i u =>
    let name := actual R (data e) (ρ e ∘ u)
    unfold expose
    split
    next eq =>
      subst i
      let test := Monotone (ρ e ∘ u) ∧ toLex (ρ e ∘ u) < toLex t
      exact Code.guarded R name test (public_pair G (ρ e) .atom (.pred j u))
        (past_slots G (ρ e) j t legal u)
    next ne =>
      exact Code.atom R name _ _ (earlier_slots G (ρ e) j t legal i u
        (lt_of_le_of_ne valid ne))
  | imp a b left right =>
    have ha : a.depth ≤ D := by simp only [Form.depth] at fit; omega
    have hb : b.depth ≤ D := by simp only [Form.depth] at fit; omega
    have pa := left data.1 e valid.1 ha
    have pb := right data.2 e valid.2 hb
    have ok := G.implication (.body j t legal) (ρ e) a b fit
    exact Code.arrow pa pb ⟨ok.1,ok.2⟩ (public_arrow G (ρ e) (expose j a) (expose j b))
  | univ a ih =>
    have ha : a.depth ≤ D := by simp only [Form.depth] at fit; omega
    let upd := data.1.2 e
    exact Code.all (fun z => ih data.2 (upd z) valid ha)
      (fun z => G.universal (.body j t legal) (ρ e) (ρ (upd z)) a ha)
      (fun z => public_all G (ρ e) (ρ (upd z)) (expose j a))

/-- At any legal occurrence of J the private body's result continuation
is an admissible argument of J. Inside the converted public body it is
not necessary to make any call back into J's body to convert a query. -/
noncomputable def recursive_equation
    (F : Form K r U) (data : Data E F) (e : E)
    (valid : earlierSymbols j F) (fit : F.depth ≤ D) :
    let inner := hidden G (.body j t legal) (ρ e) F fit
    let code := compile G R ρ j t legal F data e valid fit
    let symbol := ordinary G id (.pred j t)
    Both R symbol (ordinary G (ρ e) (expose j F))
      (Both.Sealed R symbol inner code.privateTy) code.publicTy := by
  let a := compile G R ρ j t legal F data e valid fit
  have room : (hidden G (.body j t legal) (ρ e) F fit).k <
      (ordinary G id (.pred j t)).v :=
    by
      change G.price (.body j t legal) (ρ e) F true < G.query .ordinary j (id ∘ t) false
      rw [Grid.query, if_pos (show Mode.ordinary.allowed j (id ∘ t) from ⟨legal,trivial⟩)]
      exact G.unfold_call j t legal (ρ e) F fit
  exact (Both.pack R a.privateTy room).reverse.chain a.actions

#print axioms Both.arrow
#print axioms Both.universal
#print axioms Both.unseal_pack
#print axioms AndCalls.split_pair
#print axioms Both.conj
#print axioms Both.disj
#print axioms compile
#print axioms recursive_equation

end OmegaY.PTO.Gap.Continuations
