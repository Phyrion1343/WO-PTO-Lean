import OneYTruth.Gap.CompNames

/-! Public and private contracts are instantiated before assigning
prices. Atomic comparisons become literal unit or empty contracts.
A recursive symbol remains a constant, with its actual parameters. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO.ACA
variable {K r m k L : ℕ} {X : Type} {f g : X → X}

abbrev Input (K r m : ℕ) (X : Type) := Args m ℕ (Real K r m X) X

def Input.map (f : X → X) (a : Input K r m X) : Input K r m X :=
  ⟨a.num,Real.rename f ∘ a.real,f ∘ a.ord⟩

inductive Mode (K r : ℕ) (X : Type) where
  | outer
  | localAt (j : Fin r) (t : Keys K X)

def Mode.map (f : X → X) : Mode K r X → Mode K r X
  | .outer => .outer
  | .localAt j t => .localAt j (f ∘ t)

inductive Tag (K r m : ℕ) (X : Type) where
  | unit
  | empty
  | member (n : ℕ) (y : Real K r m X)
  | query (i : Fin r) (t : Keys K X) (a : Input K r m X)
  | imp (M : Mode K r X) (v : Store K r m X) (p q : F K r m)
  | all (M : Mode K r X) (v : Store K r m X) (s : Kind) (i : ℕ) (p : F K r m)

namespace Tag
def map (f : X → X) : Tag K r m X → Tag K r m X
  | .unit => .unit
  | .empty => .empty
  | .member n y => .member n (y.rename f)
  | .query i t a => .query i (f ∘ t) (Input.map f a)
  | .imp M v p q => .imp (M.map f) (Store.map f v) p q
  | .all M v s i p => .all (M.map f) (Store.map f v) s i p

@[simp] theorem ident (t : Tag K r m X) : t.map id = t := by
  have a (z : Input K r m X) : Input.map id z = z := by
    have l : Real.rename id ∘ z.real = z.real := funext fun _ => Real.ident _
    simp only [Input.map,l,id_comp]
  have b (z : Mode K r X) : z.map id = z := by cases z <;> rfl
  cases t <;> simp only [map,id_comp,Real.ident,Store.ident,a,b]

theorem compose (t : Tag K r m X) (f g : X → X) :
    (t.map f).map g = t.map (g ∘ f) := by
  have a (z : Input K r m X) : Input.map g (Input.map f z) = Input.map (g ∘ f) z := by
    dsimp only [Input.map]
    congr 1
    funext j
    exact Real.comp _ _ _
  have b (z : Mode K r X) : (z.map f).map g = z.map (g ∘ f) := by
    cases z <;> rfl
  cases t <;> simp only [map,Real.comp,Store.compose,a,b]
  rfl

open scoped Classical in
noncomputable def bit (p : Prop) : Tag K r m X := if p then .unit else .empty

@[simp] theorem bit_eq (p : Prop) (h : p) : bit (K:=K) (r:=r) (m:=m) (X:=X) p = .unit :=
  if_pos h

@[simp] theorem bit_ne (p : Prop) (h : ¬p) : bit (K:=K) (r:=r) (m:=m) (X:=X) p = .empty :=
  if_neg h

theorem bit_map (p : Prop) : (bit (K:=K) (r:=r) (m:=m) (X:=X) p).map f = bit p := by
  unfold bit
  split <;> rfl
end Tag

variable [LinearOrder X] {sep : X} {arity : ℕ} {W : Bands arity k X}
  {w u : World L X sep} {b c x : X} {v : Store K r m X}

def Mode.ok (M : Mode K r X) (i : Fin r) (u : Keys K X) :=
  Monotone u ∧ match M with
    | .outer => True
    | .localAt j t => i < j ∨ i = j ∧ toLex u < toLex t

open scoped Classical in
noncomputable def evalAtom (M : Mode K r X) (v : Store K r m X) :
    Atom K r m → Tag K r m X
  | .bot => .empty
  | .numEq i j => .bit (v.num i = v.num j)
  | .test t i j => .bit (standard t (v.num i) (v.num j))
  | .mem i j => .member (v.num i) (v.real j)
  | .same i j => .bit (v.ord i = v.ord j)
  | .below i j => .bit (v.ord i < v.ord j)
  | .legal u => .bit (Monotone (v.ord ∘ u))
  | .past u t => .bit (Monotone (v.ord ∘ u) ∧ toLex (v.ord ∘ u) < toLex (v.ord ∘ t))
  | .call j u a => if M.ok j (v.ord ∘ u) then .query j (v.ord ∘ u) (v.arg a) else .empty

noncomputable def label (M : Mode K r X) (v : Store K r m X) :
    F K r m → Tag K r m X
  | .atom a => evalAtom M v a
  | .imp p q => .imp M v p q
  | .all s i p => .all M v s i p

def Present (w : World L X sep) (b : X) (t : Keys K X) :=
  ∀ i, t i ∈ w.ord ∧ t i < b

def Mode.present (w : World L X sep) (b : X) : Mode K r X → Prop
  | .outer => True
  | .localAt _ t => Present w b t ∧ Monotone t

theorem Ready.key (ok : Ready w b v) (u : Keys K ℕ) : Present w b (v.ord ∘ u) :=
  fun i => ok .ord (u i)

namespace World
variable {s t : Keys K X}

theorem Embed.cmp (e : Embed W w c u f) (a b) (m : a ∈ w.ord ∧ a < c)
    (n : b ∈ w.ord ∧ b < c) :
    (f a < f b ↔ a < b) ∧ (f a = f b ↔ a = b) ∧ (f a ≤ f b ↔ a ≤ b) := by
  have x : a ∈ w.low c := mem_low.mpr ⟨(ordinal m.1).mem,m.2⟩
  have y : b ∈ w.low c := mem_low.mpr ⟨(ordinal n.1).mem,n.2⟩
  exact ⟨e.mono.lt_iff_lt x y,⟨e.mono.injOn x y,congrArg f⟩,e.mono.le_iff_le x y⟩

theorem Embed.ordered (e : Embed W w c u f) (p : Present w c t) :
    Monotone (f ∘ t) ↔ Monotone t :=
  ⟨fun h i j a => (e.cmp _ _ (p i) (p j)).2.2.mp (h a),
   fun h i j a => (e.cmp _ _ (p i) (p j)).2.2.mpr (h a)⟩

theorem Embed.lex (e : Embed W w c u f) (p : Present w c s) (q : Present w c t) :
    toLex (f ∘ s) < toLex (f ∘ t) ↔ toLex s < toLex t := by
  constructor
  · rintro ⟨i,l,d⟩
    exact ⟨i,fun j h => (e.cmp _ _ (p j) (q j)).2.1.mp (l j h),
      (e.cmp _ _ (p i) (q i)).1.mp d⟩
  · rintro ⟨i,l,d⟩
    exact ⟨i,fun j h => congrArg f (l j h),(e.cmp _ _ (p i) (q i)).1.mpr d⟩

theorem Embed.allowed (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (i : Fin r) (p : Present w c t) :
    (M.map f).ok i (f ∘ t) ↔ M.ok i t := by
  cases M with
  | outer => exact and_congr (e.ordered p) Iff.rfl
  | localAt j s =>
    exact and_congr (e.ordered p)
      (or_congr Iff.rfl (and_congr Iff.rfl (e.lex p a.1)))

theorem Embed.atom (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (ok : Ready w c v) (p : Atom K r m) :
    evalAtom (M.map f) (Store.map f v) p = (evalAtom M v p).map f := by
  have A (i j) := e.cmp _ _ (ok .ord i) (ok .ord j)
  have h (u : Keys K ℕ) : (Store.map f v).ord ∘ u = f ∘ (v.ord ∘ u) := rfl
  cases p with
  | bot | mem => rfl
  | numEq | test => exact (Tag.bit_map _).symm
  | same i j =>
    simp only [evalAtom,Tag.bit_map]
    exact congrArg Tag.bit (propext (A i j).2.1)
  | below i j =>
    simp only [evalAtom,Tag.bit_map]
    exact congrArg Tag.bit (propext (A i j).1)
  | legal s =>
    simp only [evalAtom,Tag.bit_map,h,e.ordered (ok.key s)]
  | past s t =>
    simp only [evalAtom,Tag.bit_map,h,e.ordered (ok.key s),e.lex (ok.key s) (ok.key t)]
  | call j s l =>
    rw [evalAtom,evalAtom]
    have hl : (M.map f).ok j ((Store.map f v).ord ∘ s) ↔ M.ok j (v.ord ∘ s) :=
      e.allowed a j (ok.key s)
    by_cases hy : M.ok j (v.ord ∘ s)
    · rw [if_pos (hl.mpr hy),if_pos hy]
      rfl
    · rw [if_neg (mt hl.mp hy),if_neg hy]
      rfl

theorem Embed.label (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (ok : Ready w c v) (p : F K r m) :
    Comp.label (M.map f) (Store.map f v) p = (Comp.label M v p).map f := by
  cases p with
  | atom p => exact e.atom a ok p
  | imp | all => rfl

end World
end OmegaY.PTO.Gap.Comp
