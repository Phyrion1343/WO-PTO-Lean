import OneYTruth.Gap.Image
import OneYTruth.Gap.Readback

/-!
# Bounded separation for backgrounds with Kuratowski terms

The outer universe has only bounded separation. We therefore represent
an ordered pair by a finite tree of unordered pairs, never by an
unbounded existential witness. Quantification over an unordered pair
reduces to two substitutions. Testing a tree against an existing object
uses quantifiers bounded by that object. Parameters are kept in a finite
list, independently of the size of the universe.
-/
namespace OmegaY.PTO.Gap.Thin.HeadBackground
open OneY.PairPTO.ACA.Second Formula Function Reduct
open Readback (Term Test Background Inclusion)

variable {U N : Type} {V : ℕ → U → U → Prop}

structure Base (V : ℕ → U → U → Prop) : Prop where
  ext : ∀ x y, (∀ z, Mem V z x ↔ Mem V z y) → x = y
  double : ∀ x y, ∃ z, Graph.Double V z x y
  regular : ∀ a, (∃ z, Mem V z a) → ∃ z, Mem V z a ∧ ∀ w, Mem V w z → ¬Mem V w a
  sep : ∀ p : Formula, Matrix true p → ¬ p.free false 2 → ∀ σ,
    ∃ y, ∀ x, Mem V x y ↔ Mem V x (σ 1) ∧ p.Real V (fun _ => True) (update σ 0 x)
      (fun _ _ => False)

theorem weaken {p : Formula} (h : Matrix true p) : Matrix false p := by
  induction h with
  | eq => exact .eq _ _
  | mem => exact .mem _ _
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | exists' _ e => cases e
  | bd _ _ a _ ih => exact .bd _ _ a ih

theorem base (H : HeadData V) : Base V := by
  constructor
  · intro x y e
    have q := H.base _ .ext (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne] at q
    exact q e
  · intro x y
    have q := H.base _ .pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simpa (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,Mem,Graph.Double,
      update_self,update_of_ne] using q
  · intro a ne
    have q := H.base _ .reg (fun _ => a) (fun _ _ => False) (fun _ => trivial)
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne] at q
    exact q ne
  · intro p m f σ
    exact (real_select f).mp (H.base _ (.sep m f) σ (fun _ _ => False) (fun _ => trivial))

theorem head (M : Head.Model V) : Base V := by
  refine ⟨fun _ _ => Image.ext M,Image.double M,?_,
    fun p m f σ => M.separate p (weaken m) f σ (fun _ _ => False)⟩
  intro a ne
  have q := M.regular (fun _ => a) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne] at q
  exact q ne

namespace Base
variable (B : Base V)

noncomputable def dbl (x y : U) := (B.double x y).choose

theorem mem (x y z : U) : Mem V z (B.dbl x y) ↔ z = x ∨ z = y :=
  (B.double x y).choose_spec z

noncomputable def pair (x y : U) := B.dbl (B.dbl x x) (B.dbl x y)

theorem pair_spec (x y : U) : Graph.Pair V (B.pair x y) x y :=
  ⟨_,_,B.mem x x,B.mem x y,B.mem _ _⟩

theorem pair_eq {z x y : U} (p : Graph.Pair V z x y) : z = B.pair x y := by
  obtain ⟨s,d,l,r,b⟩ := p
  have a := B.ext _ _ fun t => (l t).trans (B.mem x x t).symm
  have c := B.ext _ _ fun t => (r t).trans (B.mem x y t).symm
  subst s d
  exact B.ext _ _ fun t => (b t).trans (B.mem _ _ t).symm

theorem dbl_eq (a b x y : U) :
    B.dbl a b = B.dbl x y ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  constructor
  · intro e
    have h (z) : z = a ∨ z = b ↔ z = x ∨ z = y := by
      rw [← B.mem,← B.mem,e]
    have := h a
    have := h b
    have := h x
    have := h y
    grind only
  · intro e
    apply B.ext
    intro z
    rw [B.mem,B.mem]
    grind only

end Base

def Def (V : ℕ → U → U → Prop) (P : (ℕ → U) → Prop) :=
  ∃ p : Formula, Matrix true p ∧ ¬p.free false 2 ∧
    ∀ σ, p.Real V (fun _ => True) σ (fun _ _ => False) ↔ P σ

namespace Def
variable {P Q : (ℕ → U) → Prop}

theorem congr (h : Def V P) (e : ∀ σ, P σ ↔ Q σ) : Def V Q := by
  obtain ⟨p,m,f,s⟩ := h
  exact ⟨p,m,f,fun σ => (s σ).trans (e σ)⟩

theorem neg (h : Def V P) : Def V (fun σ => ¬ P σ) := by
  obtain ⟨p,m,f,s⟩ := h
  exact ⟨.neg p,.neg m,f,fun σ => not_congr (s σ)⟩

theorem and (h : Def V P) (k : Def V Q) : Def V (fun σ => P σ ∧ Q σ) := by
  obtain ⟨p,m,f,s⟩ := h
  obtain ⟨q,n,g,t⟩ := k
  exact ⟨.and p q,.both m n,not_or.mpr ⟨f,g⟩,fun σ => and_congr (s σ) (t σ)⟩

theorem or (h : Def V P) (k : Def V Q) : Def V (fun σ => P σ ∨ Q σ) :=
  (h.neg.and k.neg).neg.congr (fun _ => by tauto)

theorem eq (x y : ℕ) (a : x ≠ 2) (b : y ≠ 2) : Def V (fun σ => σ x = σ y) :=
  ⟨.eq x y,.eq _ _,fun h => h.2.elim a.symm b.symm,fun _ => Iff.rfl⟩

theorem bind (h : Def V P) (i j : ℕ) (e : i ≠ j) (f : j ≠ 2) :
    Def V (fun σ => ∃ u, Mem V u (σ j) ∧ P (update σ i u)) := by
  obtain ⟨p,m,g,s⟩ := h
  refine ⟨bounded i j p,.bd _ _ e m,?_,?_⟩
  · rintro ⟨a,b|b⟩
    · exact b.2.elim (a rfl) f.symm
    · exact g b
  · intro σ
    simp only [bounded,Real,bel,Mem,update_self,update_of_ne e.symm,s]

end Def

/-- Leaves denote existing objects. A fork denotes an unordered pair. -/
inductive Tree where
  | leaf (j : ℕ)
  | fork (a b : Tree)

namespace Tree
variable (B : Base V)

noncomputable def eval (σ : ℕ → U) : Tree → U
  | .leaf j => σ j
  | .fork a b => B.dbl (eval σ a) (eval σ b)

def Fits (k : ℕ) : Tree → Prop
  | .leaf j => j ≠ 2 ∧ j < k
  | .fork a b => Fits k a ∧ Fits k b

variable {a b : Tree} {k : ℕ}

theorem Fits.step (h : Fits k a) : Fits (k+1) a := by
  induction a with
  | leaf j => exact ⟨h.1,Nat.lt_succ_of_lt h.2⟩
  | fork _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

theorem stable (h : Fits k a) (σ : ℕ → U) (z : U) :
    eval B (update σ k z) a = eval B σ a := by
  induction a with
  | leaf j => exact update_of_ne (Nat.ne_of_lt h.2) _ _
  | fork _ _ ih jh => exact congrArg₂ B.dbl (ih h.1) (jh h.2)

theorem leaf_eq (a : Tree) (l : 3 ≤ k) (h : Fits k a) (j : ℕ) (t : Fits k (.leaf j)) :
    Def V (fun σ => σ j = eval B σ a) := by
  induction a generalizing j k with
  | leaf x => exact Def.eq _ _ t.1 h.1
  | fork a b ih jh =>
    have f : Fits (k+1) (.leaf k) := ⟨by omega,by omega⟩
    have u := ih (k := k+1) (by omega) (Fits.step h.1) k f
    have v := jh (k := k+1) (by omega) (Fits.step h.2) k f
    have ne := (Nat.ne_of_lt t.2).symm
    refine (((u.bind k j ne t.1).and (v.bind k j ne t.1)).and
      (((u.or v).neg.bind k j ne t.1).neg)).congr ?_
    intro σ
    simp only [update_self,stable B h.1,stable B h.2,eval]
    constructor
    · rintro ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,r⟩
      apply B.ext
      intro z
      rw [B.mem]
      exact ⟨fun hz => Classical.byContradiction (fun n => r ⟨z,hz,n⟩),
        fun e => e.elim (fun w => w.symm ▸ hx) (fun w => w.symm ▸ hy)⟩
    · intro e
      rw [e]
      exact ⟨⟨⟨_,(B.mem _ _ _).mpr (.inl rfl),rfl⟩,⟨_,(B.mem _ _ _).mpr (.inr rfl),rfl⟩⟩,
        fun ⟨_,m,n⟩ => n ((B.mem _ _ _).mp m)⟩

theorem equal (l : 3 ≤ k) (h : Fits k a) (t : Fits k b) :
    Def V (fun σ => eval B σ a = eval B σ b) := by
  induction a generalizing b with
  | leaf j => exact leaf_eq B b l t j h
  | fork a c ih jh =>
    cases b with
    | leaf j => exact (leaf_eq B _ l h j t).congr (fun _ => eq_comm)
    | fork x y =>
      refine (((ih h.1 t.1).and (jh h.2 t.2)).or
        ((ih h.1 t.2).and (jh h.2 t.1))).congr (fun _ => ?_)
      exact (B.dbl_eq _ _ _ _).symm

theorem member (l : 3 ≤ k) (h : Fits k a) (t : Fits k b) :
    Def V (fun σ => Mem V (eval B σ a) (eval B σ b)) := by
  cases b with
  | fork x y =>
    exact ((equal B l h t.1).or (equal B l h t.2)).congr fun _ => (B.mem _ _ _).symm
  | leaf j =>
    have f : Fits (k+1) (.leaf k) := ⟨by omega,by omega⟩
    have u := leaf_eq B _ (by omega) (Fits.step h) k f
    refine (u.bind k j (Nat.ne_of_lt t.2).symm t.1).congr ?_
    intro σ
    simp only [update_self,stable B h,eval,exists_eq_right]

end Tree

/-- Parameters occupy consecutive slots starting at 3. -/
def params : Term U → List U
  | .var _ => []
  | .param x => [x]
  | .pair a b => params a ++ params b

def constants : Test U → List U
  | .mem a b => params a ++ params b
  | .neg p => constants p
  | .and p q => constants p ++ constants q
  | .someIn _ a p => params a ++ constants p

variable (B : Base V)
    {k : ℕ} {ρ : ℕ → Tree} {σ : ℕ → U} {L : List U}

def join (x y : Tree) := Tree.fork (.fork x x) (.fork x y)

noncomputable def expand (L : List U) (ρ : ℕ → Tree) : Term U → Tree := by
  classical
  exact fun
    | .var i => ρ i
    | .param x => .leaf (L.idxOf x + 3)
    | .pair a b => join (expand L ρ a) (expand L ρ b)

theorem split {a b : List U} (h : a ++ b ⊆ L) : a ⊆ L ∧ b ⊆ L :=
  ⟨fun _ m => h (List.mem_append.mpr (.inl m)),fun _ m => h (List.mem_append.mpr (.inr m))⟩

theorem expand_fits (a : Term U) (c : L.length + 3 ≤ k) (r : ∀ i, Tree.Fits k (ρ i))
    (sub : params a ⊆ L) : Tree.Fits k (expand L ρ a) := by
  classical
  induction a with
  | var i => exact r i
  | param x =>
    have h : x ∈ L := sub (by simp [params])
    have e : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr h
    rw [expand]
    exact ⟨by omega,by omega⟩
  | pair a b ih jh =>
    have sub := split (a := params a) (b := params b) sub
    have p := ih sub.1
    exact ⟨⟨p,p⟩,p,jh sub.2⟩

def Has (L : List U) (σ : ℕ → U) := ∀ n (h : n < L.length), σ (n+3) = L[n]

theorem expand_eval (a : Term U) (sub : params a ⊆ L) (s : Has L σ) :
    Tree.eval B σ (expand L ρ a) = a.eval B.pair (fun i => Tree.eval B σ (ρ i)) := by
  classical
  induction a with
  | var => rfl
  | param x =>
    have h : x ∈ L := sub (by simp [params])
    have e : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr h
    exact (s _ e).trans (List.getElem_idxOf e)
  | pair a b ih jh =>
    have sub := split (a := params a) (b := params b) sub
    exact congrArg₂ B.pair (ih sub.1) (jh sub.2)

/-- Only environments carrying the parameters are used subsequently. -/
def Describes (V : ℕ → U → U → Prop) (L : List U) (P : (ℕ → U) → Prop) :=
  ∃ Q, Def V Q ∧ ∀ σ, Has L σ → (Q σ ↔ P σ)

namespace Describes
variable {P Q : (ℕ → U) → Prop}

theorem neg (h : Describes V L P) : Describes V L (fun σ => ¬ P σ) := by
  obtain ⟨p,m,s⟩ := h
  exact ⟨_,m.neg,fun σ e => not_congr (s σ e)⟩

theorem and (h : Describes V L P) (q : Describes V L Q) :
    Describes V L (fun σ => P σ ∧ Q σ) := by
  obtain ⟨_,m,s⟩ := h
  obtain ⟨_,n,t⟩ := q
  exact ⟨_,m.and n,fun σ e => and_congr (s σ e) (t σ e)⟩

theorem or (h : Describes V L P) (q : Describes V L Q) :
    Describes V L (fun σ => P σ ∨ Q σ) := by
  obtain ⟨_,m,s⟩ := h
  obtain ⟨_,n,t⟩ := q
  exact ⟨_,m.or n,fun σ e => or_congr (s σ e) (t σ e)⟩

theorem congr (h : Describes V L P) (e : ∀ σ, Has L σ → (P σ ↔ Q σ)) : Describes V L Q := by
  obtain ⟨_,m,s⟩ := h
  exact ⟨_,m,fun σ u => (s σ u).trans (e σ u)⟩

end Describes

theorem bounded_tree (c : L.length + 3 ≤ k) (r : ∀ j, Tree.Fits k (ρ j))
    (a : Tree) (t : Tree.Fits k a) (i : ℕ) (P : (ℕ → U) → Prop)
    (sub : ∀ {j} (τ : ℕ → Tree), L.length + 3 ≤ j → (∀ n, Tree.Fits j (τ n)) →
      Describes V L (fun σ => P (fun n => Tree.eval B σ (τ n)))) :
    Describes V L (fun σ => ∃ u, Mem V u (Tree.eval B σ a) ∧
      P (update (fun n => Tree.eval B σ (ρ n)) i u)) := by
  cases a with
  | fork x y =>
    have f (b : Tree) (m : Tree.Fits k b) :
        Describes V L (fun σ => P (update (fun n => Tree.eval B σ (ρ n)) i
          (Tree.eval B σ b))) := by
      have d (n : ℕ) : Tree.Fits k (update ρ i b n) := by
        by_cases e : n = i
        · subst n; rwa [update_self]
        · rw [update_of_ne e]; exact r _
      refine (sub _ c d).congr ?_
      intro σ _
      have e : (fun n => Tree.eval B σ (update ρ i b n)) =
          update (fun n => Tree.eval B σ (ρ n)) i (Tree.eval B σ b) := by
        funext n
        by_cases a : n = i
        · subst n; simp
        · simp only [update_of_ne a]
      rw [e]
    refine ((f x t.1).or (f y t.2)).congr ?_
    intro σ _
    simp only [Tree.eval,B.mem]
    constructor
    · rintro (h|h)
      · exact ⟨_,.inl rfl,h⟩
      · exact ⟨_,.inr rfl,h⟩
    · rintro ⟨u,h,g⟩
      rcases h with rfl|rfl
      · exact .inl g
      · exact .inr g
  | leaf j =>
    have d (n : ℕ) : Tree.Fits (k+1) (update ρ i (.leaf k) n) := by
      by_cases e : n = i
      · subst n
        rw [update_self]
        exact ⟨by omega,by omega⟩
      · rw [update_of_ne e]
        exact (r n).step
    obtain ⟨q,m,g⟩ := sub _ (by omega) d
    refine ⟨_,m.bind k j (Nat.ne_of_lt t.2).symm t.1,?_⟩
    intro σ s
    refine exists_congr fun u => and_congr Iff.rfl ?_
    have e : Has L (update σ k u) := by
      intro n l
      rw [update_of_ne (by omega : n+3 ≠ k)]
      exact s n l
    have a : (fun n => Tree.eval B (update σ k u) (update ρ i (.leaf k) n)) =
        update (fun n => Tree.eval B σ (ρ n)) i u := by
      funext n
      by_cases z : n = i
      · subst n
        simp only [update_self,Tree.eval]
      · simp only [update_of_ne z,Tree.stable B (r n)]
    exact (g _ e).trans (Iff.of_eq (congrArg P a))

theorem describes (p : Test U) (sub : constants p ⊆ L) (c : L.length + 3 ≤ k)
    (r : ∀ j, Tree.Fits k (ρ j)) :
    Describes V L (fun σ => p.holds (Mem V) B.pair (fun j => Tree.eval B σ (ρ j))) := by
  induction p generalizing k ρ with
  | mem a b =>
    have m := split (a := params a) (b := params b) sub
    refine ⟨_,Tree.member B (show 3 ≤ k by omega) (expand_fits a c r m.1)
      (expand_fits b c r m.2),?_⟩
    intro σ s
    simp only [expand_eval B a m.1 s,expand_eval B b m.2 s,Test.holds]
  | neg _ ih => exact (ih sub c r).neg
  | and p q ih jh =>
    have m := split (a := constants p) (b := constants q) sub
    exact (ih m.1 c r).and (jh m.2 c r)
  | someIn i a p ih =>
    have m := split (a := params a) (b := constants p) sub
    refine (bounded_tree B c r _ (expand_fits a c r m.1) i (p.holds (Mem V) B.pair)
      (fun _ l d => ih m.2 l d)).congr ?_
    intro σ s
    simp only [expand_eval B a m.1 s,Test.holds]

theorem separate (a : U) (p : Test U) :
    ∃ b, ∀ z, Mem V z b ↔ Mem V z a ∧ p.holds (Mem V) B.pair (fun _ => z) := by
  let L := constants p
  let σ := fun i : ℕ => L.getD (i-3) a
  have good (x : U) : Has L (update (update σ 1 a) 0 x) := by
    intro n h
    simp (disch := omega) only [σ,update_of_ne,Nat.add_sub_cancel,List.getD_eq_getElem L a h]
  obtain ⟨q,⟨f,m,b,u⟩,g⟩ := describes B p (L := L) (ρ := fun _ => .leaf 0)
    (fun _ t => t) (le_refl _) (fun _ => ⟨by decide,by omega⟩)
  obtain ⟨t,d⟩ := B.sep _ m b (update σ 1 a)
  refine ⟨t,fun z => ?_⟩
  rw [d,update_self,u,g _ (good z)]
  simp only [Tree.eval,update_self]

noncomputable def make (num : N → U) (w : U)
    (ok : ∀ t, Mem V t w ↔ ∃ n, num n = t) : Background N where
  U := U
  mem := Mem V
  pair := B.pair
  num := num
  omega := w
  numbers := ok
  regular := B.regular
  separate := separate B

variable (H : HeadData V) (e : N ≃ Num V)

noncomputable def outer : Background N :=
  make (base H) (fun n => (e n).val) H.omega (by
    intro t
    constructor
    · intro m
      obtain ⟨n,d⟩ := e.surjective ⟨t,(H.numbers _).mpr m⟩
      exact ⟨n,congrArg Subtype.val d⟩
    · rintro ⟨n,rfl⟩
      exact (H.numbers _).mp (e n).property)

noncomputable def inner : Background N :=
  make (head H.model) (fun n => ⟨(e n).val,H.num_old (e n)⟩) ⟨H.omega,H.shared⟩ (by
    intro t
    constructor
    · intro m
      obtain ⟨n,d⟩ := e.surjective ⟨t.val,(H.numbers _).mpr m⟩
      exact ⟨n,Subtype.ext (congrArg (fun q : Num V => q.val) d)⟩
    · rintro ⟨n,rfl⟩
      exact (H.numbers _).mp (e n).property)

noncomputable def inclusion : Inclusion (inner H e) (outer H e) where
  map := Subtype.val
  nums _ := rfl
  pairs x y := (base H).pair_eq ((Image.pair_part H _ x y).mp ((head H.model).pair_spec x y))
  mem _ _ := Iff.rfl
  transitive z y m := ⟨⟨z,H.closed y.property m⟩,rfl⟩

theorem row (g : Old V) (n : N) (a : Old V) :
    (inner H e).row g n a ↔ Graph.Entry (part V) g ⟨(e n).val,H.num_old (e n)⟩ a := by
  let b := head H.model
  let x : Old V := ⟨(e n).val,H.num_old (e n)⟩
  constructor
  · intro m
    exact ⟨_,m,b.pair_spec x a⟩
  · rintro ⟨z,m,p⟩
    rw [b.pair_eq p] at m
    exact m

theorem represents {A : N → Prop} (a : Reals V (A ∘ e.symm)) :
    (outer H e).represents A := by
  obtain ⟨u,_,d⟩ := a
  refine ⟨u,fun n => ?_⟩
  change read V u (e n) ↔ A n
  rw [d,comp_apply,Equiv.symm_apply_apply]

end OmegaY.PTO.Gap.Thin.HeadBackground
