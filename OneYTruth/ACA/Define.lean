import OneYTruth.ACA.Syntax
import OneYTruth.ACA.GeoNumbers

/-!
# Arithmetic definability and closure

The unary predicate P is a parameter. All other parameters are numbers.
A template represents a property of valuations with finitely many
additional number parameters. By requiring that these parameters can be
moved above any sufficiently large cutoff, templates are closed under
conjunction even when their original parameters conflict.
-/
namespace OneY.PairPTO.ACA

def Definable {N : Type} (V : Nat → N → N → Prop) (P : N → Prop) (p : N → Prop) : Prop :=
  ∃ (f : Fml) (ρ : Nat → N) (x : Nat), ∀ n, p n ↔ f.Real V P (Function.update ρ x n)

variable {N : Type} {V : Nat → N → N → Prop} {P : N → Prop}

/-- The property may use numbered variables. All auxiliary parameters
can be assigned indices above any sufficiently large threshold. -/
def Template (V : Nat → N → N → Prop) (P : N → Prop) (p : (Nat → N) → Prop) : Prop :=
  ∃ b : Nat, (∀ ρ σ : Nat → N, (∀ i, i < b → ρ i = σ i) → (p ρ ↔ p σ)) ∧ ∀ k ≥ b, ∃ (f : Fml) (ρ : Nat → N),
    ∀ σ, (∀ j, k ≤ j → σ j = ρ j) → (p σ ↔ f.Real V P σ)

def Definable₂ (V : Nat → N → N → Prop) (P : N → Prop) (r : N → N → Prop) : Prop :=
  ∀ i j : Nat, Template V P (fun σ => r (σ i) (σ j))

def Definable₃ (V : Nat → N → N → Prop) (P : N → Prop) (r : N → N → N → Prop) : Prop :=
  ∀ i j k : Nat, Template V P (fun σ => r (σ i) (σ j) (σ k))

abbrev DefFn (V : Nat → N → N → Prop) (P : N → Prop) (f : N → N) : Prop :=
  Definable₂ V P (fun a b => f a = b)

abbrev DefFn₂ (V : Nat → N → N → Prop) (P : N → Prop) (f : N → N → N) : Prop :=
  Definable₃ V P (fun a b c => f a b = c)

namespace Template
variable {p q : (Nat → N) → Prop}

theorem of_eq (h : Template V P p) (e : ∀ σ, p σ ↔ q σ) : Template V P q :=
  (show p = q from funext fun σ => propext (e σ)) ▸ h

theorem neg (h : Template V P p) : Template V P (fun σ => ¬p σ) := by
  obtain ⟨b,sp,e⟩ := h
  refine ⟨b,fun ρ σ h => not_congr (sp ρ σ h),fun k hk => ?_⟩
  obtain ⟨f,ρ,ok⟩ := e k hk
  exact ⟨f.neg,ρ,fun σ a => not_congr (ok σ a)⟩

theorem and (h : Template V P p) (g : Template V P q) :
    Template V P (fun σ => p σ ∧ q σ) := by
  obtain ⟨b,sp,e⟩ := h
  obtain ⟨c,sq,d⟩ := g
  refine ⟨max b c,fun ρ σ h => and_congr (sp ρ σ fun i t => h i (by omega))
    (sq ρ σ fun i t => h i (by omega)),fun k hk => ?_⟩
  obtain ⟨f,ρ,a⟩ := e k (by omega)
  let m := max k f.bound
  obtain ⟨t,τ,u⟩ := d m (by unfold m; omega)
  refine ⟨f.and t,fun j => if j < m then ρ j else τ j,fun σ hs => ?_⟩
  have eq : q σ ↔ t.Real V P σ := u σ (fun j hj => by
    exact (hs j (by unfold m at hj; omega)).trans (if_neg (not_lt_of_ge hj)))
  let δ := fun j => if j < m then σ j else ρ j
  have hδ : ∀ j, k ≤ j → δ j = ρ j := by
    intro j hj
    unfold δ
    split
    · next lt => exact (hs j hj).trans (if_pos lt)
    · rfl
  have feq : f.Real V P δ ↔ f.Real V P σ :=
    f.real_agree (fun i hi => if_pos (show i < m by unfold m; omega))
  have swap : p δ ↔ p σ := by
    exact sp _ _ (fun j hj => if_pos (show j < m by unfold m; omega))
  exact and_congr (swap.symm.trans ((a δ hδ).trans feq)) eq

theorem ex (h : Template V P p) (j : Nat) :
    Template V P (fun σ => ∃ n, p (Function.update σ j n)) := by
  obtain ⟨b,sp,e⟩ := h
  refine ⟨max b (j+1),?_,fun k hk => ?_⟩
  · refine fun ρ σ hs => exists_congr fun n => sp _ _ fun i hi => ?_
    by_cases ij : i = j
    · subst i; simp
    · rw [Function.update_of_ne ij,Function.update_of_ne ij,hs i (by omega)]
  · obtain ⟨f,ρ,ok⟩ := e k (by omega)
    refine ⟨.ex j f,ρ,fun σ hσ => ?_⟩
    rw [Fml.Real]
    exact exists_congr fun n => ok _ fun i hi => by
      rw [Function.update_of_ne (show i ≠ j by omega),hσ i hi]

theorem unary {r : N → Prop} {i : Nat} (h : Template V P (fun σ => r (σ i))) :
    Definable V P r := by
  obtain ⟨b,_,e⟩ := h
  obtain ⟨f,ρ,ok⟩ := e (b+i+1) (by omega)
  refine ⟨f,ρ,i,fun n => ?_⟩
  have a := ok (Function.update ρ i n) fun j hj =>
    Function.update_of_ne (show j ≠ i by omega) _ _
  simpa using a

end Template

theorem Definable.use {r : N → Prop} (h : Definable V P r) (i : Nat) :
    Template V P (fun σ => r (σ i)) := by
  obtain ⟨f,ρ,x,d⟩ := h
  refine ⟨i+1,fun σ τ a => by simp only [a i (by omega)],fun k hk => ?_⟩
  let mov := fun j => if j = x then i else k+j
  have inj : Function.Injective mov := by
    intro j l h
    unfold mov at h
    split at h <;> split at h <;> omega
  refine ⟨f.rename mov,fun j => ρ (j-k),fun σ hs => ?_⟩
  change r (σ i) ↔ _
  rw [d,f.real_rename inj]
  apply f.real_agree
  intro j _
  by_cases e : j = x
  · subst j; simp [mov]
  · simp only [Function.comp_apply,mov,if_neg e,Function.update_of_ne e]
    rw [hs (k+j) (by omega)]
    simp

section
variable [Nonempty N]

theorem Definable.predicate (V : Nat → N → N → Prop) (P : N → Prop) :
    Definable V P P :=
  ⟨.pred 0,fun _ => Classical.arbitrary N,0,fun n => by simp [Fml.Real]⟩

end

theorem Definable.neg {p : N → Prop} (h : Definable V P p) :
    Definable V P (fun x => ¬p x) :=
  Template.unary (i := 0) (h.use 0).neg

theorem Definable.and {p q : N → Prop} (h : Definable V P p) (g : Definable V P q) :
    Definable V P (fun x => p x ∧ q x) :=
  Template.unary (i := 0) ((h.use 0).and (g.use 0))

section
variable [Nonempty N]

theorem Definable₂.rel (V : Nat → N → N → Prop) (P : N → Prop) (r : Nat) :
    Definable₂ V P (V r) := by
  intro i j
  exact ⟨i+j+1,fun σ τ h => by simp only [h i (by omega),h j (by omega)],
    fun _ _ => ⟨.rel r i j,fun _ => Classical.arbitrary N,fun _ _ => Iff.rfl⟩⟩

theorem DefFn.id (V : Nat → N → N → Prop) (P : N → Prop) : DefFn V P (fun i => i) := by
  intro i j
  exact ⟨i+j+1,fun σ τ h => by simp only [h i (by omega),h j (by omega)],
    fun _ _ => ⟨.eq i j,fun _ => Classical.arbitrary N,fun _ _ => Iff.rfl⟩⟩

end

theorem DefFn.const (V : Nat → N → N → Prop) (P : N → Prop) (a : N) :
    DefFn V P (fun _ => a) := by
  intro _ j
  refine ⟨j+1,fun σ τ h => by simp only [h j (by omega)],fun k hk =>
    ⟨.eq k j,fun _ => a,fun σ hs => ?_⟩⟩
  rw [Fml.Real,hs k le_rfl]

theorem Definable₂.ex {r : N → N → Prop} (h : Definable₂ V P r) :
    Definable V P (fun i => ∃ j, r i j) := by
  apply Template.unary (i := 0)
  exact ((h 0 1).ex 1).of_eq (fun _ => by simp)

theorem Definable.subst {p : N → Prop} {f : N → N} (hp : Definable V P p)
    (hf : DefFn V P f) : Definable V P (fun i => p (f i)) := by
  apply Template.unary (i := 0)
  exact (((hf 0 1).and (hp.use 1)).ex 1).of_eq (fun _ => by simp)

theorem DefFn.comp {f g : N → N} (hf : DefFn V P f) (hg : DefFn V P g) :
    DefFn V P (fun i => f (g i)) := by
  intro i j
  let k := i+j+1
  apply (((hg i k).and (hf k j)).ex k).of_eq
  intro σ
  have ik : i ≠ k := by unfold k; omega
  have jk : j ≠ k := by unfold k; omega
  simp [ik,jk]

theorem Definable₂.pre {f g : N → N} {r : N → N → Prop} (h : Definable₂ V P r)
    (hf : DefFn V P f) (hg : DefFn V P g) : Definable V P (fun i => r (f i) (g i)) := by
  apply Template.unary (i := 0)
  exact ((((hf 0 1).and ((hg 0 2).and (h 1 2))).ex 2).ex 1).of_eq (fun _ => by simp)

theorem DefFn₂.comp {f g : N → N} {a : N → N → N} (h : DefFn₂ V P a)
    (hf : DefFn V P f) (hg : DefFn V P g) : DefFn V P (fun i => a (f i) (g i)) := by
  intro i j
  let k := i+j+1
  let m := k+1
  apply ((((hf i k).and ((hg i m).and (h k m j))).ex m).ex k).of_eq
  intro σ
  have ik : i ≠ k := by unfold k; omega
  have jk : j ≠ k := by unfold k; omega
  have im : i ≠ m := by unfold m k; omega
  have jm : j ≠ m := by unfold m k; omega
  have km : k ≠ m := by unfold m; omega
  simp [ik,jk,im,jm,km]

/-- Binary definability obtained from all unary substitutions by
pairing the two arguments, then using the two coordinate projections. -/
theorem Definable₂.restore {pair : N → N → N} {left right : N → N}
    (hp : DefFn₂ V P pair) (hl : DefFn V P left) (hr : DefFn V P right)
    (fst : ∀ i j, left (pair i j) = i) (snd : ∀ i j, right (pair i j) = j)
    {r : N → N → Prop}
    (h : ∀ {f g}, DefFn V P f → DefFn V P g → Definable V P (fun i => r (f i) (g i))) :
    Definable₂ V P r := by
  intro i j
  let k := i+j+1
  apply (((hp i j k).and ((h hl hr).use k)).ex k).of_eq
  intro σ
  have ik : i ≠ k := by unfold k; omega
  have jk : j ≠ k := by unfold k; omega
  simp [ik,jk,fst,snd]

/-- Pairing is needed as a definable function, with no constraint on
codes outside its range. We use explicit definable graphs for the finite
sequence operations. Arithmetic induction only concerns formulas with P. -/
structure DefArithmetic (V : Nat → N → N → Prop) (P : N → Prop)
    [LinearOrder N] [Zero N] where
  S : N → N
  zero : ∀ n : N, 0 ≤ n
  next : ∀ i j, S i ≤ j ↔ i < j
  ind : ∀ {p}, Definable V P p → p 0 → (∀ i, p i → p (S i)) → ∀ i, p i
  succ : DefFn V P S
  le : Definable₂ V P (· ≤ ·)
  pair : N → N → N
  left : N → N
  right : N → N
  pair_fn : DefFn₂ V P pair
  left_fn : DefFn V P left
  right_fn : DefFn V P right
  fst : ∀ i j, left (pair i j) = i
  snd : ∀ i j, right (pair i j) = j
  atIndex : N → N → N
  index_fn : DefFn₂ V P atIndex
  append : ∀ c n x, ∃ d, atIndex d n = x ∧ ∀ i, i < n → atIndex d i = atIndex c i

variable [LinearOrder N] [Zero N]

def DefArithmetic.model (D : DefArithmetic V P) : Geo.Model N where
  set := Definable V P
  fn := DefFn V P
  S := D.S
  zero := D.zero
  next := D.next
  ind := D.ind
  ident := DefFn.id V P
  const := DefFn.const V P
  succ h := D.succ.comp h
  comp h g := DefFn.comp h g
  subst h g := Definable.subst h g
  conj h g := Definable.and h g
  neg h := Definable.neg h
  le h g := D.le.pre h g
  proj {p} h := Definable₂.ex (Definable₂.restore D.pair_fn D.left_fn D.right_fn
    D.fst D.snd (r := p) h)
  graph {u} h := Definable₂.restore D.pair_fn D.left_fn D.right_fn D.fst D.snd
    (r := fun i j => u i = j) h
  pair := D.pair
  left := D.left
  right := D.right
  pair_fn h g := D.pair_fn.comp h g
  left_fn := D.left_fn
  right_fn := D.right_fn
  fst := D.fst
  snd := D.snd
  atIndex := D.atIndex
  index_fn h g := D.index_fn.comp h g
  append := D.append

theorem DefArithmetic.bin (D : DefArithmetic V P) {r : N → N → Prop}
    (h : Definable₂ V P r) : Geo.Bin D.model r := fun a b => h.pre a b

theorem DefArithmetic.ti (D : DefArithmetic V P) {r : N → N → Prop}
    (h : ∀ (f : Fml) (ρ : Nat → N) (x : Nat),
      let p := fun n => f.Real V P (Function.update ρ x n)
      (∀ i, (∀ j, r j i → p j) → p i) → ∀ i, p i) : Geo.TI D.model r := by
  rintro p ⟨f,ρ,x,e⟩ g
  exact fun i => (e i).mpr (h f ρ x (fun a pre =>
    (e a).mp (g a (fun j l => (e j).mpr (pre j l)))) i)

end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.DefArithmetic.model
