import OneYTruth.Gap.AuxQuery

/-! First-order scripts on sets with rank and history queries.
The dummy ordinal is kept in position zero. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Script
open SetTree (Obj Point elem Edge Link Diagram Bisim Same)
variable {B : Frame K 2 (m+1) N R O} {A : SetTree.Arithmetic B.test B.sets}
  {v : Val N R O}


inductive Form (K : ℕ) where
  | bot
  | eq (x y : ℕ)
  | mem (x y : ℕ)
  | atRank (x o : ℕ)
  | old (u : Keys K ℕ) (x : ℕ)
  | imp (p q : Form K)
  | someSet (x : ℕ) (p : Form K)
  | someOrd (x : ℕ) (p : Form K)

namespace Form

def eval {Z : Type} (mem : Z → Z → Prop) (ρ : Z → O)
    (J : Lex (Keys K O) → Z → Prop) (σ : ℕ → Z) (τ : ℕ → O) : Form K → Prop
  | .bot => False
  | .eq x y => σ x = σ y
  | .mem x y => mem (σ x) (σ y)
  | .atRank x o => ρ (σ x) = τ o
  | .old u x => J (toLex (τ ∘ u)) (σ x)
  | .imp p q => eval mem ρ J σ τ p → eval mem ρ J σ τ q
  | .someSet x p => ∃ z, eval mem ρ J (update σ x z) τ p
  | .someOrd x p => ∃ a, eval mem ρ J σ (update τ x a) p

def args (x y : ℕ) : Names :=
  let f := fun i => if i = 0 then x else y
  ⟨f,f,id⟩

def key (u : Keys K ℕ) (i : ℕ) :=
  if h : i < K+1 then u ⟨i,h⟩ + 1 else 0

def run : Form K → F K 2 (m+1)
  | .bot => F.bot
  | .eq x y => equal.rename (args x y)
  | .mem x y => belong.rename (args x y)
  | .atRank x o => rank.rename ⟨fun _ => x,fun _ => x,fun i => if i = 0 then o+1 else 0⟩
  | .old u x => query.rename ⟨fun _ => x,fun _ => x,key u⟩
  | .imp p q => (run p).imp (run q)
  | .someSet x p => setAt x (run p)
  | .someOrd x p => F.ex .ord (x+1) (run p)

end Form

def corr (B : Frame K 2 (m+1) N R O) {A : SetTree.Arithmetic B.test B.sets}
    (v : Val N R O) (σ : ℕ → Obj A) :=
  ∀ j, ∃ q : Point A, represents B v j q ∧ elem q = σ j

theorem corr.more {σ : ℕ → Obj A} (l : corr B v σ) (x : ℕ) (q : Point A) (r : R)
    (g : Ranking.names B q.graph.rel r) :
    corr B (bind v x q.root r) (update σ x (elem q)) := by
  intro j
  by_cases e : j = x
  · subst j
    exact ⟨q,by simp [represents,bind,g]⟩
  obtain ⟨z,b,f⟩ := l j
  exact ⟨z,by simpa [represents,bind,e] using And.intro b f⟩

def tail (v : Val N R O) := fun i => v.ord (i+1)

theorem corr.atoms {σ : ℕ → Obj A} (l : corr B v σ) (x y : ℕ) :
    (B.holds v (Form.run (.eq x y)) ↔ σ x = σ y) ∧
    (B.holds v (Form.run (.mem x y)) ↔ SetTree.mem (σ x) (σ y)) := by
  obtain ⟨q,u,e⟩ := l x
  obtain ⟨z,w,f⟩ := l y
  have a : represents B (v.subst (Form.args x y)) 0 q := by
    simpa [represents,Val.subst,Form.args] using u
  have b : represents B (v.subst (Form.args x y)) 1 z := by
    simpa [represents,Val.subst,Form.args] using w
  simp only [Form.run,F.rename_spec,← e,← f]
  exact ⟨equal_iff a b,belong_iff a b⟩

theorem corr.lookup {σ : ℕ → Obj A} (l : corr B v σ) (u : Keys K ℕ) (x : ℕ) :
    B.holds v (Form.run (.old u x)) ↔ Joint.row B (v.ord 0) (toLex (tail v ∘ u)) (σ x) := by
  obtain ⟨q,g,e⟩ := l x
  let w := v.subst ⟨fun _ => x,fun _ => x,Form.key u⟩
  have a : represents B w 0 q := g
  have b : w.ord ∘ keys K = tail v ∘ u := by
    funext i
    simp only [w,Val.subst,comp_apply,keys,Form.key,dif_pos i.isLt,tail]
  have c : w.ord (K+1) = v.ord 0 := by simp [w,Val.subst,Form.key]
  rw [Form.run,F.rename_spec,query_iff a,b,c,e]

variable [LinearOrder O] {p : F K 2 (m+1)} (h : Good B (Joint.signature p))
include h
theorem correct (t : Keys K O) (f : Form K) {σ : ℕ → Obj A} (l : corr B v σ) :
    (B.mask 1 t).holds v f.run ↔
      f.eval SetTree.mem (Ranking.rank h rfl (v.ord 0))
        (Joint.row (B.mask 1 t) (v.ord 0)) σ (tail v) := by
  have b : corr (B.mask 1 t) v σ := l
  induction f generalizing σ v with
  | bot => rfl
  | eq x y => exact (b.atoms _ _).1
  | mem x y => exact (b.atoms _ _).2
  | atRank x o =>
    obtain ⟨q,a,e⟩ := l x
    erw [Form.run,F.rename_spec,Form.eval,← e]
    exact rank_iff h t (q:=q) a
  | old u x => exact b.lookup u x
  | imp _ _ i j => exact imp_congr (i l b) (j l b)
  | someSet x f ih =>
    erw [Form.run,setAt_iff (B:=B.mask 1 t) A,Form.eval]
    constructor
    · rintro ⟨q,r,a,s⟩
      exact ⟨elem q,(ih (l.more x q r a) (b.more x q r a)).mp s⟩
    rintro ⟨z,u⟩
    obtain ⟨q,rfl⟩ := SetTree.points z
    obtain ⟨r,a⟩ := Ranking.exists_name (B:=B) q.graph.rel
    exact ⟨q,r,a,(ih (l.more x q r a) (b.more x q r a)).mpr u⟩
  | someOrd x f ih =>
    erw [Form.run,F.ex_ord,Form.eval]
    apply exists_congr
    intro o
    let w := {v with ord := update v.ord (x+1) o}
    have g : tail w = update (tail v) x o := by
      funext i
      by_cases e : i = x <;> simp [w,tail,e]
    have a : w.ord 0 = v.ord 0 := by simp [w]
    exact (ih (v:=w) (σ:=σ) l b).trans (by erw [a,g])

#print axioms correct
end Script
end OmegaY.PTO.Gap.Aux
