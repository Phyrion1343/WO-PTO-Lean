import OneYTruth.OmegaPTO.Transport

/-!
# Transport of typed name dependencies through a cut

Heap names are free variables. Each quantifier sort has its own de Bruijn
indices. A numeric term is stored as its fixed syntax code and contains no
heap addresses. The finite type description also retains the hidden stage
of a recursive-body connective. This is about typed names and their order,
not about evaluation of proof programs.
-/

namespace OmegaY.PTO.Gap
open OmegaY.Keys

universe u v w z a b

/-- One ordinal name contains every slot of its block, including the guard. -/
abbrev OBlock (L : Nat) (X : Type u) := Fin (L+1) → X

inductive NRef (A : Type u) where
  | bound (i : Nat)
  | free (x : A)

namespace NRef

variable {A : Type u} {B : Type v} {C : Type w}

def map (f : A → B) : NRef A → NRef B
  | .bound i => .bound i
  | .free x => .free (f x)

def Supports (p : A → Prop) : NRef A → Prop
  | .bound _ => True
  | .free x => p x

@[simp] theorem map_map (g : B → C) (f : A → B) (x : NRef A) :
    (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl

theorem map_congr_on {p : A → Prop} {f g : A → B} (x : NRef A) (hx : x.Supports p)
    (h : ∀ i, p i → f i = g i) : x.map f = x.map g := by
  cases x with
  | bound _ => rfl
  | free i => exact congrArg NRef.free (h i hx)

theorem map_list {p : A → Prop} {f g : A → B} (xs : List (NRef A))
    (hx : ∀ x ∈ xs, x.Supports p) (h : ∀ i, p i → f i = g i) :
    xs.map (map f) = xs.map (map g) := by
  exact List.map_congr_left (fun x hmem => map_congr_on x (hx x hmem) h)

end NRef

/-- Logical types. The two extra constructors carry the current recursive
stage and continuation argument. The external real is never a heap name. -/
inductive NameTy (K : Nat) (R : Type u) (O : Type v) where
  | bot
  | arithmetic (code : Nat)
  | external (term : Nat)
  | member (term : Nat) (x : NRef R)
  | ordLt (x y : NRef O)
  | ordEq (x y : NRef O)
  | predicate (id : Nat) (stage : Fin K → NRef O) (terms : List Nat)
      (reals : List (NRef R)) (ords : List (NRef O))
  | atStage (stage : Fin K → NRef O) (body : NameTy K R O)
  | imp (dom cod : NameTy K R O)
  | allN (body : NameTy K R O)
  | allR (body : NameTy K R O)
  | allO (body : NameTy K R O)
  | kont (arg : NameTy K R O)

/-- The free ordinal slot `none` is the witness to be rebound.
A free `some p` is a fixed ordinal parameter. These slots are separate
from the bound variables of quantifiers inside the formula. -/
abbrev PublicTy (K L n : Nat) := NameTy K (Fin n) (Option (OBlock L (Fin n)))

namespace NameTy
variable {K L n : Nat} {R : Type u} {O : Type v} {R' : Type w} {O' : Type z}
    {R'' : Type a} {O'' : Type b}

def rename (f : R → R') (g : O → O') : NameTy K R O → NameTy K R' O'
  | .bot => .bot
  | .arithmetic e => .arithmetic e
  | .external t => .external t
  | .member t x => .member t (x.map f)
  | .ordLt x y => .ordLt (x.map g) (y.map g)
  | .ordEq x y => .ordEq (x.map g) (y.map g)
  | .predicate i q ts rs os =>
    .predicate i (fun j => (q j).map g) ts (rs.map (NRef.map f)) (os.map (NRef.map g))
  | .atStage q s => .atStage (fun j => (q j).map g) (rename f g s)
  | .imp d c => .imp (rename f g d) (rename f g c)
  | .allN t => .allN (rename f g t)
  | .allR t => .allR (rename f g t)
  | .allO t => .allO (rename f g t)
  | .kont t => .kont (rename f g t)

def Supports (p : R → Prop) (q : O → Prop) : NameTy K R O → Prop
  | .bot | .arithmetic _ | .external _ => True
  | .member _ x => x.Supports p
  | .ordLt x y | .ordEq x y => x.Supports q ∧ y.Supports q
  | .predicate _ t _ rs os =>
    (∀ j, (t j).Supports q) ∧ (∀ x ∈ rs, x.Supports p) ∧ (∀ y ∈ os, y.Supports q)
  | .atStage t s => (∀ j, (t j).Supports q) ∧ Supports p q s
  | .imp d c => Supports p q d ∧ Supports p q c
  | .allN t | .allR t | .allO t | .kont t => Supports p q t

theorem rename_comp (P : NameTy K R O) (f : R → R') (g : O → O')
    (e : R' → R'') (h : O' → O'') :
    (P.rename f g).rename e h = P.rename (e ∘ f) (h ∘ g) := by
  have comp {A : Type u} {B : Type w} {C : Type a} (s : B → C) (r : A → B) :
      NRef.map s ∘ NRef.map r = NRef.map (s ∘ r) :=
    funext (NRef.map_map s r)
  have comp' : NRef.map h ∘ NRef.map g = NRef.map (h ∘ g) :=
    funext (NRef.map_map h g)
  induction P <;> simp_all only [rename, NRef.map_map, List.map_map, comp e f]

theorem rename_congr_on {p : R → Prop} {q : O → Prop}
    (P : NameTy K R O) (hp : P.Supports p q) {f f' : R → R'} {g g' : O → O'}
    (hr : ∀ i, p i → f i = f' i) (ho : ∀ i, q i → g i = g' i) :
    P.rename f g = P.rename f' g' := by
  induction P with
  | bot | arithmetic | external => rfl
  | member t x => exact congrArg (member t) (x.map_congr_on hp hr)
  | ordLt x y =>
    exact congrArg₂ ordLt (x.map_congr_on hp.1 ho) (y.map_congr_on hp.2 ho)
  | ordEq x y =>
    exact congrArg₂ ordEq (x.map_congr_on hp.1 ho) (y.map_congr_on hp.2 ho)
  | predicate i t ts rs os =>
    simp only [rename, funext (fun j => (t j).map_congr_on (hp.1 j) ho),
      NRef.map_list rs hp.2.1 hr, NRef.map_list os hp.2.2 ho]
  | atStage t s ih =>
    exact congrArg₂ atStage (funext (fun j => (t j).map_congr_on (hp.1 j) ho)) (ih hp.2)
  | imp _ _ idom icod => exact congrArg₂ imp (idom hp.1) (icod hp.2)
  | allN _ ih => exact congrArg allN (ih hp)
  | allR _ ih => exact congrArg allR (ih hp)
  | allO _ ih => exact congrArg allO (ih hp)
  | kont _ ih => exact congrArg kont (ih hp)

variable {X : Type u}

/-- No hidden or visible free name, other than the witness itself,
can involve a point at or after the guard. -/
def Frozen (P : PublicTy K L n) (c : Fin n) : Prop :=
  P.Supports (· < c) (fun o => ∀ a, o = some a → ∀ j, a j < c)

def openWitness (P : PublicTy K L n) (witness : OBlock L (Fin n)) :
    NameTy K (Fin n) (OBlock L (Fin n)) :=
  P.rename id (fun o => o.getD witness)

def atNames (T : NameTy K (Fin n) (OBlock L (Fin n))) (f : Fin n → X) :
    NameTy K X (OBlock L X) :=
  T.rename f (fun t => f ∘ t)

def interpret (P : PublicTy K L n) (f : Fin n → X) (witness : OBlock L X) :
    NameTy K X (OBlock L X) :=
  P.rename f (fun o => o.elim witness (fun t => f ∘ t))

theorem public_rebind (P : PublicTy K L n) (a : OBlock L (Fin n)) (f g : Fin n → X)
    (c : Fin n) (fix : ∀ i, i < c → g i = f i) (hp : P.Frozen c) :
    (P.openWitness a).atNames g = P.interpret f (g ∘ a) := by
  unfold atNames openWitness interpret
  rw [rename_comp]
  apply P.rename_congr_on hp fix
  rintro (_|w) h
  · rfl
  · exact funext (fun j => fix (w j) (h w rfl j))

end NameTy

namespace OBlock
variable {L K n : Nat} {X : Type u} [LinearOrder X]

theorem before_guard (a : OBlock L (Fin n)) {f g : Fin n → X} {c : Fin n}
    (below : ∀ i, g i < f c) (j : Fin (L+1)) : (g ∘ a) j < f c :=
  below (a j)

theorem overlap_iff {f g : Fin n → X} {c : Fin n} (sf : StrictMono f) (sg : StrictMono g)
    (fix : ∀ i, i < c → g i = f i) (below : ∀ i, g i < f c) (i j : Fin n) :
    g i = f j ↔ i = j ∧ i < c := by
  constructor
  · intro h
    have hlt := sf.lt_iff_lt.mp (h ▸ below i : f j < f c)
    have heq := sg.injective (h.trans (fix j hlt).symm)
    exact ⟨heq,heq.symm ▸ hlt⟩
  · rintro ⟨rfl,h⟩
    exact fix _ h

/-- Two overlapping copies of a name must agree throughout the frozen block.
The converse holds when the block is fully below the guard. -/
theorem same_block_iff {f g : Fin n → X} {c : Fin n} (sf : StrictMono f) (sg : StrictMono g)
    (fix : ∀ i, i < c → g i = f i) (below : ∀ i, g i < f c)
    (w z : OBlock L (Fin n)) :
    g ∘ w = f ∘ z ↔ w = z ∧ ∀ i, w i < c := by
  constructor
  · intro h
    have hi := fun i => (overlap_iff sf sg fix below (w i) (z i)).mp (congrFun h i)
    exact ⟨funext (fun i => (hi i).1),fun i => (hi i).2⟩
  · rintro ⟨rfl,h⟩
    exact funext (fun i => fix _ (h i))

theorem order_iff {f g : Fin n → X} (sf : StrictMono f) (sg : StrictMono g)
    (a b : OBlock L (Fin n)) (i j : Fin (L+1)) :
    (g ∘ a) i < (g ∘ b) j ↔ (f ∘ a) i < (f ∘ b) j :=
  sg.lt_iff_lt.trans sf.lt_iff_lt.symm

theorem eq_iff {f g : Fin n → X} (sf : StrictMono f) (sg : StrictMono g)
    (a b : OBlock L (Fin n)) :
    g ∘ a = g ∘ b ↔ f ∘ a = f ∘ b := by
  constructor
  · intro e
    exact congrArg (f ∘ ·) (funext (fun i => sg.injective (congrFun e i)))
  · intro e
    exact congrArg (g ∘ ·) (funext (fun i => sf.injective (congrFun e i)))

variable {O : Type v} [LinearOrder O]

/-- A finite diagram of ordered disjoint blocks. `O` can be the local
order of names appearing in a single state. Membership in it does not
mean that all ordinal names have been globally enumerated. -/
structure Packing (L : Nat) (O : Type v) (X : Type u) [LinearOrder O] [LinearOrder X] where
  block : O → OBlock L X
  inside : ∀ a, StrictMono (block a)
  across : ∀ {a b}, a < b → ∀ i j, block a i < block b j

namespace Packing
variable {Y : Type w} [LinearOrder Y]

def relabel (p : Packing L O X) (f : X → Y) (hf : StrictMono f) : Packing L O Y where
  block a := f ∘ p.block a
  inside a := hf.comp (p.inside a)
  across ab i j := hf (p.across ab i j)

/-- The final coordinate carries the local depth, all earlier ones use guard points. -/
def slot (p : Packing L O X) (t : Fin (K+1) → O) (d : Fin (L+1)) : Key (K+1) X :=
  toLex fun i => ↑(p.block (t i) (if i = Fin.last K then d else 0))

def slotTemplate (p : Packing L O (Fin n)) (t : Fin (K+1) → O)
    (d : Fin (L+1)) : Template (K+1) n :=
  fun i => some (p.block (t i) (if i = Fin.last K then d else 0))

theorem slot_eval (p : Packing L O (Fin n)) (t : Fin (K+1) → O) (d : Fin (L+1))
    (f : Fin n → X) (hf : StrictMono f) :
    eval (p.slotTemplate t d) f = (p.relabel f hf).slot t d := rfl

theorem slot_fits (p : Packing L O X) (t : Fin (K+1) → O) (ht : Monotone t)
    (d : Fin (L+1)) {x : X} (h : p.block (t (Fin.last K)) (Fin.last L) ≤ x) :
    Fits (p.slot t d) x := by
  have step (i j : Fin (K+1)) (le : i ≤ j) :
      p.block (t i) (if i = Fin.last K then d else 0) ≤
        p.block (t j) (if j = Fin.last K then d else 0) := by
    rcases (ht le).lt_or_eq with lt|eq
    · exact (p.across lt _ _).le
    rw [eq]
    apply (p.inside _).monotone
    by_cases exactLast : i = Fin.last K
    · rw [le_antisymm (Fin.le_last j) (exactLast ▸ le : Fin.last K ≤ j), exactLast]
    · rw [if_neg exactLast]
      exact Fin.zero_le _
  constructor
  · exact fun _ _ e => WithTop.coe_le_coe.mpr (step _ _ e)
  · intro i y eq
    have h' := (step i _ (Fin.le_last i)).trans
      (((p.inside _).monotone (Fin.le_last _)).trans h)
    have e : p.block (t i) (if i = Fin.last K then d else 0) = y := WithTop.coe_injective eq
    exact e ▸ h'

theorem slot_strict (p : Packing L O X) (t : Fin (K+1) → O) :
    StrictMono (p.slot t) := by
  intro a b h
  refine ⟨Fin.last K,?_,?_⟩
  · intro i hi
    simp only [slot, Pi.toLex_apply, if_neg hi.ne]
  · simp only [slot, Pi.toLex_apply, WithTop.coe_lt_coe]
    exact p.inside _ h

/-- Even a lower key whose last coordinate lies to the right of the
cut takes precedence over every local offset of the control stage. -/
theorem slot_earlier (p : Packing L O X) {s t : Fin (K+1) → O}
    (h : toLex s < toLex t) (a b : Fin (L+1)) : p.slot s a < p.slot t b := by
  obtain ⟨i,pre,lt⟩ := h
  refine ⟨i,?_,WithTop.coe_lt_coe.mpr (p.across lt _ _)⟩
  intro j hj
  have ne := (hj.trans_le (Fin.le_last i)).ne
  simp only [slot, Pi.toLex_apply, if_neg ne, (show s j = t j from pre j hj)]

end Packing
end OBlock
end OmegaY.PTO.Gap

#print axioms OmegaY.PTO.Gap.NameTy.rename_comp
#print axioms OmegaY.PTO.Gap.NameTy.rename_congr_on
#print axioms OmegaY.PTO.Gap.NameTy.public_rebind
#print axioms OmegaY.PTO.Gap.OBlock.overlap_iff
#print axioms OmegaY.PTO.Gap.OBlock.same_block_iff
#print axioms OmegaY.PTO.Gap.OBlock.order_iff
#print axioms OmegaY.PTO.Gap.OBlock.eq_iff
#print axioms OmegaY.PTO.Gap.OBlock.Packing.slot_eval
#print axioms OmegaY.PTO.Gap.OBlock.Packing.slot_fits
#print axioms OmegaY.PTO.Gap.OBlock.Packing.slot_strict
#print axioms OmegaY.PTO.Gap.OBlock.Packing.slot_earlier

namespace OmegaY.PTO.Gap.NameTy
universe u
variable {K L n : Nat} {X : Type u} [LinearOrder X]

/-- Typed fields of a physical record may not depend on a later name.
The guard block of a registered name is treated as one record. -/
def Prior (P : NameTy K (Fin n) (OBlock L (Fin n))) (i : Fin n) : Prop :=
  P.Supports (· < i) (fun a => ∀ d, a d < i)

omit [LinearOrder X] in
theorem prior_agree (P : NameTy K (Fin n) (OBlock L (Fin n))) {i c : Fin n}
    (hp : P.Prior i) (lt : i < c) {f g : Fin n → X}
    (fix : ∀ j, j < c → g j = f j) : P.atNames g = P.atNames f := by
  apply P.rename_congr_on hp
  · exact fun j p => fix _ (p.trans lt)
  · exact fun _ p => funext (fun d => fix _ ((p d).trans lt))

/-- A physical table with both copies and no additional occupied points.
This glues type fields, not arbitrary proof values. -/
theorem glue (T : Fin n → NameTy K (Fin n) (OBlock L (Fin n)))
    (prior : ∀ i, (T i).Prior i)
    {f g : Fin n → X} {c : Fin n} (sf : StrictMono f) (sg : StrictMono g)
    (fix : ∀ i, i < c → g i = f i) (below : ∀ i, g i < f c) :
    ∃ table : X → Option (NameTy K X (OBlock L X)),
      (∀ i, table (f i) = some ((T i).atNames f)) ∧
      (∀ i, table (g i) = some ((T i).atNames g)) ∧
      (∀ x, table x = none ↔ (∀ i, x ≠ f i) ∧ (∀ i, x ≠ g i)) := by
  classical
  let table (x : X) : Option (NameTy K X (OBlock L X)) :=
    if h : ∃ i, x = f i then some ((T h.choose).atNames f)
    else if p : ∃ j, x = g j then some ((T p.choose).atNames g)
    else none
  refine ⟨table,?_,?_,?_⟩
  · intro i
    have h : ∃ j, f i = f j := ⟨i,rfl⟩
    simp only [table,dif_pos h, ← sf.injective h.choose_spec]
  · intro i
    by_cases h : ∃ j, g i = f j
    · have heq := (OBlock.overlap_iff sf sg fix below _ _).mp h.choose_spec
      rw [show table (g i) = _ from dif_pos h]
      rw [← heq.1,prior_agree _ (prior i) heq.2 fix]
    · have p : ∃ j, g i = g j := ⟨i,rfl⟩
      simp only [table,dif_neg h,dif_pos p, ← sg.injective p.choose_spec]
  · intro x
    by_cases h : ∃ i, x = f i
    · rw [show table x = _ from dif_pos h]
      exact iff_of_false (by simp) (fun r => r.1 h.choose h.choose_spec)
    by_cases p : ∃ j, x = g j
    · simp only [table,dif_neg h,dif_pos p]
      exact iff_of_false (by simp) (fun r => r.2 p.choose p.choose_spec)
    · simp only [table,dif_neg h,dif_neg p]
      exact iff_of_true trivial ⟨fun i e => h ⟨i,e⟩, fun j e => p ⟨j,e⟩⟩

end OmegaY.PTO.Gap.NameTy

#print axioms OmegaY.PTO.Gap.NameTy.glue
