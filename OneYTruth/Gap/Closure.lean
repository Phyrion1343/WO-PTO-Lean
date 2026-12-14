import OneYTruth.Gap.Outer
import OneYTruth.Gap.Names

/-!
# From internal Def rows to the outer bounded separation schema

The environment of an external formula is represented only up to its
finite variable bound. No code for an entire external assignment or for a
sequence of representatives of nonstandard length is requested. We use
the local truth equations for standard formulas, leaving all nonstandard
codes in the internal satisfaction relation.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Function Formula
open Names Certificates Tarski
universe u

theorem Matrix.forget {p : Formula} (m : Matrix true p) : Matrix false p := by
  induction m with
  | eq => exact .eq _ _
  | mem => exact .mem _ _
  | neg _ h => exact .neg h
  | both _ _ h k => exact .both h k
  | exists' _ h => cases h
  | bd _ _ _ _ h => exact .exists' _ rfl (.both (.mem _ _) h)

variable {I : Type u} [LinearOrder I] {X F J V N : Type} [LinearOrder N]
    {S : System I X} {A : Data I S.Obj F J V N}
    {i : I} {r : Entry S.Obj F V}

def signed (S : System I X) (i : I) (_ : ℕ) (x y : S.level i) := S.mem x.val y.val
abbrev RowModel (A : Data I S.Obj F J V N) (i : I) (r : Entry S.Obj F V) :=
  A.structureAt i r.domain r.values

/-- 'Matches' constrains only a standard finite prefix. Invalid updates,
including assignment of a point outside the current domain, must not
validate the matrix of an existential. -/
structure NotationAt (S : System I X) (A : Data I S.Obj F J V N) (i : I)
    (r : Entry S.Obj F V) where
  gen : S.Generation A i r
  row : A.Local i r
  code : Formula → F
  idx : ℕ → J
  slot : ∀ p, A.free (code p) = idx 0
  eqn : ∀ x y, A.syntaxCode.node (code (.eq x y)) = .equal (idx x) (idx y)
  mem : ∀ x y, A.syntaxCode.node (code (bel x y)) = .member (idx x) (idx y)
  neg : ∀ p, A.syntaxCode.node (code (.neg p)) = .neg (code p)
  conj : ∀ p q, A.syntaxCode.node (code (.and p q)) = .conj (code p) (code q)
  ex : ∀ x p, A.syntaxCode.node (code (.ex x p)) = .ex (idx x) (code p)
  equality : ∀ x y, (RowModel A i r).same x y ↔ x = y
  membership : ∀ x y, (RowModel A i r).mem x y ↔ S.mem x y
  Matches : ℕ → V → (ℕ → S.level i) → Prop
  pack : ∀ n σ, ∃ v, Matches n v σ
  legal : ∀ {n v σ}, Matches n v σ → ∀ p, Matrix false p → p.bound ≤ n → A.params i r (code p) v
  lookup : ∀ {n v σ}, Matches n v σ → ∀ x, x < n → ∀ z,
    (RowModel A i r).read v (idx x) z ↔ z = (σ x).val
  put : ∀ {n v σ}, Matches n v σ → ∀ x, x < n → ∀ (z : S.level i) w,
    (RowModel A i r).assign v (idx x) z.val w → Matches n w (update σ x z)
  range : ∀ {n v σ}, Matches n v σ → ∀ x, x < n → ∀ z w,
    (RowModel A i r).assign v (idx x) z w → ∀ f, (f,w) ∈ r.truth → z ∈ S.level i

namespace NotationAt
variable (C : NotationAt S A i r) {p : Formula} {n : ℕ} {σ : ℕ → S.level i} {v : V}

theorem atom (h : C.Matches n v σ) (x y : ℕ) (b : max (x+1) (y+1) ≤ n)
    (R : S.Obj → S.Obj → Prop) :
    (RowModel A i r).atom R v (C.idx x) (C.idx y) ↔ R (σ x).val (σ y).val := by
  simp only [Tarski.Model.atom,C.lookup h x (by omega),C.lookup h y (by omega)]
  simp

def holds (S : System I X) (i : I) (σ : ℕ → S.level i) (p : Formula) :=
  p.Real (signed S i) (fun _ => True) σ (fun _ _ => False)

theorem truth (m : Matrix false p) (b : p.bound ≤ n) (h : C.Matches n v σ) :
    (C.code p,v) ∈ r.truth ↔ holds S i σ p := by
  induction m generalizing v σ with
  | eq x y =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.eq x y) b).2,C.eqn,Tarski.Model.eval,
      C.atom h x y b,C.equality]
    exact Subtype.val_inj
  | mem x y =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.mem x y) b).2,C.mem,Tarski.Model.eval,
      C.atom h x y b,C.membership]
    rfl
  | neg m ih =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.neg m) b).2,C.neg,Tarski.Model.eval]
    exact not_congr (ih b h)
  | both a d ih jh =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.both a d) b).2,C.conj,Tarski.Model.eval]
    exact and_congr (ih (max_le_iff.mp b).1 h) (jh (max_le_iff.mp b).2 h)
  | @exists' p x _ m ih =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.exists' x rfl m) b).2,C.ex,Tarski.Model.eval]
    have l : x < n := (max_le_iff.mp b).1
    constructor
    · rintro ⟨z,w,a,t⟩
      let y : S.level i := ⟨z,C.range h x l z w a _ t⟩
      exact ⟨y,(ih (max_le_iff.mp b).2 (C.put h x l y w a)).mp t⟩
    · rintro ⟨z,hz⟩
      obtain ⟨w,a⟩ := (RowModel A i r).exists_update v (C.idx x) z.val
      exact ⟨_,w,a,(ih (max_le_iff.mp b).2 (C.put h x l z w a)).mpr hz⟩
  | @bd p x y ne m ih =>
    rw [C.row.truth,and_iff_right (C.legal h _ (.bd x y ne m) b).2]
    unfold bounded
    rw [C.ex,Tarski.Model.eval]
    have l : x < n := (max_le_iff.mp b).1
    have d : (bel x y).bound ≤ n ∧ p.bound ≤ n := max_le_iff.mp (max_le_iff.mp b).2
    have sub (z : S.level i) (w) (a : (RowModel A i r).assign v (C.idx x) z.val w) :
        (C.code ((bel x y).and p),w) ∈ r.truth ↔ holds S i (update σ x z) ((bel x y).and p) := by
      have t := C.put h x l z w a
      rw [C.row.truth,and_iff_right (C.legal t _ (.both (.mem x y) m) (max_le d.1 d.2)).2,
        C.conj,Tarski.Model.eval,C.row.truth,and_iff_right (C.legal t _ (.mem x y) d.1).2,
        C.mem,Tarski.Model.eval,C.atom t x y d.1,C.membership]
      exact and_congr Iff.rfl (ih d.2 t)
    constructor
    · rintro ⟨z,w,a,t⟩
      let u : S.level i := ⟨z,C.range h x l z w a _ t⟩
      exact ⟨u,(sub u w a).mp t⟩
    · rintro ⟨z,hz⟩
      obtain ⟨w,a⟩ := (RowModel A i r).exists_update v (C.idx x) z.val
      exact ⟨_,w,a,(sub z w a).mpr hz⟩


include C in
theorem define (m : Matrix false p) (σ : ℕ → S.level i) :
    ∃ y, ∀ x, S.mem x y ↔ ∃ z : S.level i, z.val = x ∧ holds S i (update σ 0 z) p := by
  let n := max 1 p.bound
  have pos : 0 < n := by unfold n; omega
  have l : p.bound ≤ n := le_max_right _ _
  obtain ⟨v,h⟩ := C.pack n σ
  obtain ⟨t,_,desc⟩ := C.gen.build _ _ (C.legal h p m l)
  refine ⟨S.name t,fun x => ?_⟩
  have hn := C.gen.names (j := i) desc x
  rw [C.gen.members] at hn
  rw [hn,C.slot]
  constructor
  · rintro ⟨k,w,_,a,rw⟩
    rw [C.gen.dom] at k
    exact ⟨⟨x,k⟩,rfl,(C.truth m l (C.put h 0 pos ⟨x,k⟩ w a)).mp rw⟩
  · rintro ⟨z,rfl,hz⟩
    obtain ⟨w,a⟩ := (RowModel A i r).exists_update v (C.idx 0) z.val
    have t := C.put h 0 pos z w a
    exact ⟨C.gen.dom.symm ▸ z.property,w,(C.legal t p m l).1,a,(C.truth m l t).mpr hz⟩

end NotationAt


variable {P : ℕ → S.Obj → S.Obj → Prop}
  {σ : ℕ → S.Obj} {ζ : ℕ → S.Obj → Prop} {D : (S.Obj → Prop) → Prop}

/-- Enough rows to accommodate any fixed finite list of parameters.
The stage ordering is not assumed to be externally well-founded. -/
structure Diagram (S : System I X)
    (P : ℕ → S.Obj → S.Obj → Prop) where
  member : Mem P = S.mem
  next : ∀ i : I, ∃ j, i < j
  define : ∀ {i j : I}, i < j → ∀ {p : Formula}, Matrix false p → ∀ σ : ℕ → S.level i,
    ∃ y ∈ S.level j, ∀ x, S.mem x y ↔
      ∃ z : S.level i, z.val = x ∧ NotationAt.holds S i (update σ 0 z) p
  least : S.Minima

namespace Diagram
variable (B : Diagram S P)
include B

theorem fit (σ : ℕ → S.Obj) (k : ℕ) :
    ∃ i, ∀ j, j < k → σ j ∈ S.level i := by
  induction k with
  | zero =>
    obtain ⟨x,_⟩ := S.onto (σ 0)
    exact ⟨S.stage x,fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ k ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨x,hx⟩ := S.onto (σ k)
    obtain ⟨l,lt⟩ := B.next (S.stage x)
    refine ⟨max i l,fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with lt'|rfl
    · exact S.nested (le_max_left _ _) (h j lt')
    · exact ⟨x,lt.trans_le (le_max_right _ _),hx⟩

theorem comprehend {p : Formula} (m : Matrix true p) (k : ℕ)
    (bound : ∀ i, (∀ j, j < k → σ j ∈ S.level i) →
      ∀ x, p.Real P D (update σ 0 x) ζ → x ∈ S.level i) :
    ∃ y, ∀ x, Mem P x y ↔ p.Real P D (update σ 0 x) ζ := by
  let n := max 1 (max k p.bound)
  obtain ⟨i,h⟩ := B.fit σ n
  let τ : ℕ → S.level i := fun j =>
    if l : j < n then ⟨σ j,h j l⟩ else ⟨σ 0,h 0 (by unfold n; omega)⟩
  let e : S.level i ↪ S.Obj := ⟨Subtype.val,Subtype.val_injective⟩
  have faithful : ∀ x y, Mem (signed S i) x y ↔ Mem P (e x) (e y) := by
    rw [B.member]; exact fun _ _ => Iff.rfl
  have down : ∀ y z, Mem P z (e y) → ∃ x, e x = z := by
    rw [B.member]; exact fun y z hz => ⟨⟨z,S.transitive hz y.property⟩,rfl⟩
  have step (z : S.level i) : NotationAt.holds S i (update τ 0 z) p ↔
      p.Real P D (update σ 0 z.val) ζ := by
    apply Iff.trans (m.absolute e faithful down
      (ρ := e ∘ update τ 0 z) (E := D) (θ := ζ) (fun _ => rfl))
    refine (Ren.identity p).transfer ?_ (fun _ _ => rfl)
    intro j hj
    have l : j < n := (free_lt hj).trans_le ((le_max_right _ _).trans (le_max_right _ _))
    by_cases b : j = 0
    · subst j; simp [e]
    simp [e,τ,l,update_of_ne b]
  obtain ⟨j,lt⟩ := B.next i
  obtain ⟨y,_,hy⟩ := B.define lt m.forget τ
  refine ⟨y,fun x => ?_⟩
  rw [B.member,hy]
  constructor
  · rintro ⟨z,rfl,t⟩
    exact (step z).mp t
  · intro t
    have k' : k ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have ok := bound i (fun j l => h j (l.trans_le k')) x t
    exact ⟨⟨x,ok⟩,rfl,(step ⟨x,ok⟩).mpr t⟩


theorem outer_axioms (inf : Valid P D infinityAx) {p : Formula} (b : Basic true p) :
    Valid P D p := by
  intro σ ζ ok
  cases b with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,bel,Real,update_self,
      update_of_ne]
    intro h
    exact S.extensional fun z => by rw [← B.member]; exact h z
  | empty =>
    obtain ⟨y,hy⟩ := B.comprehend (σ := σ) (ζ := ζ) (D := D)
      (.neg (.eq 0 0)) 0 (fun _ _ _ h => (h rfl).elim)
    refine ⟨y, (real_all _ _).mpr fun z => ?_⟩
    simp (disch := decide) only [Real,update_self,update_of_ne]
    exact fun m => (hy z).mp m rfl
  | pair =>
    let τ := update (update σ 1 (σ 0)) 2 (σ 1)
    obtain ⟨y,hy⟩ := B.comprehend (σ := τ) (ζ := ζ) (D := D)
      (p := alt (.eq 0 1) (.eq 0 2)) (.neg (.both (.neg (.eq _ _)) (.neg (.eq _ _)))) 3
      (by
        intro i h z t
        simp (disch := decide) only [real_alt,Real,update_self,update_of_ne] at t
        exact t.elim (fun e => e.symm ▸ h 1 (by decide)) (fun e => e.symm ▸ h 2 (by decide)))
    refine ⟨y,(real_all _ _).mpr fun z => ?_⟩
    simpa (disch := decide) only [real_iffF,real_alt,Real,bel,Mem,τ,update_self,update_of_ne]
      using hy z
  | union =>
    let τ := update σ 1 (σ 0)
    obtain ⟨y,hy⟩ := B.comprehend (σ := τ) (ζ := ζ) (D := D)
      (.bd 2 1 (by decide) (.mem 0 2)) 2 (by
        intro i h z t
        simp (disch := decide) only [bounded,bel,Real,update_self,update_of_ne] at t
        obtain ⟨w,m,l⟩ := t
        apply S.transitive (b := w)
        · rw [← B.member]; exact l
        · apply S.transitive (b := τ 1) _ (h 1 (by decide))
          rw [← B.member]; exact m)
    refine ⟨y,(real_all _ _).mpr fun z => ?_⟩
    simpa (disch := decide) only [real_iffF,bounded,Real,bel,Mem,τ,update_self,update_of_ne]
      using hy z
  | infinity => exact inf σ ζ ok
  | reg =>
    have r := S.regular B.least (σ 0)
    rw [← B.member] at r
    simpa (disch := decide) only [regAx,real_imp,real_all,Real,Mem,update_self,update_of_ne]
      using r
  | sep m f =>
    apply (real_select f).mpr
    obtain ⟨y,hy⟩ := B.comprehend (σ := σ) (ζ := ζ) (D := D)
      (.both (.mem 0 1) m) 2 (by
        intro i h z t
        apply S.transitive (b := σ 1) _ (h 1 (by decide))
        rw [← B.member]
        simpa (disch := decide) only [bel,Real,Mem,update_self,update_of_ne] using t.1)
    refine ⟨y,fun z => ?_⟩
    simpa (disch := decide) only [bel,Real,Mem,update_self,update_of_ne] using hy z

end Diagram
#print axioms NotationAt.truth
#print axioms NotationAt.define
#print axioms Diagram.comprehend
#print axioms Diagram.outer_axioms

end OmegaY.PTO.Gap.Thin
