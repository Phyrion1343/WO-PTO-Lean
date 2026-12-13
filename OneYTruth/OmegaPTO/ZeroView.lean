import OneYTruth.OmegaPTO.ZeroReflect
import OneYTruth.OmegaPTO.ZeroRank

/-! One-axis tables in an arbitrary zero-arity band witness. -/
namespace OmegaY.PTO.Zero
open Fair OneY.PairPTO Ordinal
variable {X : Type} [LinearOrder X] {r i j n m c u x y : Nat} {W : Bands 0 r X}
    {f : Nat → X} {b : X} {D E : Scores}

structure View (W : Bands 0 r X) (n : Nat) (D : Scores) (b : X) (f : Nat → X) : Prop where
  inc : Inc n f
  bd : ∀ {x}, x < n → f x < b
  read : ∀ {x y j}, x < y → y < n → j < D 0 x y → Trail W j (f x) (f y)

theorem View.start (W : Bands 0 (n+1) X) :
    ∃ f, View W n Scores.initial W.E f := by
  obtain ⟨a,s,h,p⟩ := W.clique n
  let f (i : Nat) := if l : i < n then a ⟨i,l⟩ else W.E
  refine ⟨f,?_,?_,?_⟩
  · intro x y xy yn
    simp only [f,dif_pos yn,dif_pos (xy.trans yn)]
    exact s xy
  · intro x xn
    rw [show f x = a ⟨x,xn⟩ from dif_pos xn]
    exact h _
  · intro x y j xy yn l
    simp only [f,dif_pos yn,dif_pos (xy.trans yn)]
    exact .single (p _ _ xy _ (l.trans_le (show Scores.initial 0 x y ≤ n from
      (show x+1 ≤ n by omega))))

theorem View.step (v : View W n D b f) (cu : c < u) (un : u < n)
    (pay : i+1 ≤ D 0 c u) : ∃ F, View W (n+(u-c)) (Scores.copy D c u 0 i) b F := by
  have inc : StrictMono (fun a : Fin u => f a.val) := fun x y l => v.inc l (y.isLt.trans un)
  have bd (a : Fin u) := v.inc a.isLt un
  obtain ⟨g,s,h,l,p,q⟩ := reflect_path (v.read cu un (show i < D 0 c u from pay)) inc bd
  let F := extend f g c
  have fixed (a : Fin u) (ac : a.val < c) : g a = f a.val := l a (v.inc ac (cu.trans un))
  have keepF (x : Nat) : F (old c u x) = f x := extend_old cu fixed
  have newF {x : Nat} (xu : x < u) : F x = g ⟨x,xu⟩ := extend_new xu
  have pre (x : Nat) (xc : x < c) : F x = f x := (newF (xc.trans cu)).trans (fixed _ xc)
  refine ⟨F,v.inc.extend cu s h,?_,?_⟩
  · intro x xn
    by_cases t : x < u
    · rw [newF t]
      exact (h _).trans (v.bd (cu.trans un))
    · rw [show F x = f (x-(u-c)) from dif_neg t]
      exact v.bd (by omega)
  intro x y j xy yn price
  by_cases yu : y < u
  · rw [newF (xy.trans yu),newF yu]
    rw [Scores.copy,Score.copy_internal yu] at price
    exact p j _ _ (v.read xy (yu.trans un) price)
  have cy : c ≤ y-(u-c) := by omega
  have yn' : y-(u-c) < n := by omega
  have ey : old c u (y-(u-c)) = y := by rw [old_ge cy]; omega
  rw [← ey,keepF]
  by_cases xc : x < c
  · rw [pre _ xc]
    rw [Scores.copy,Score.copy,if_neg yu,if_pos xc] at price
    exact v.read (by omega) yn' price
  by_cases xu : x < u
  · rw [newF xu]
    have e := cross (D:=D) (j:=i) cu (le_of_not_gt xc) xu cy
    change Scores.copy D c u 0 i 0 x (old c u (y-(u-c))) = _ at e
    rw [ey] at e
    rw [e] at price
    have a := q j ⟨x,xu⟩ (by omega) (v.read (x:=x) xu un (show j < D 0 x u by omega))
    rcases lt_or_eq_of_le cy with t|t
    · exact a.trans (v.read t yn' (by omega))
    · rw [← t]; exact a
  have ex : old c u (x-(u-c)) = x := by rw [old_ge (by omega : c ≤ x-(u-c))]; omega
  rw [← ex,keepF]
  have lt : x-(u-c) < y-(u-c) := by omega
  rw [Scores.copy,Score.copy,if_neg yu,if_neg xc,if_neg xu,Score.updated_above le_rfl] at price
  exact v.read lt yn' price

theorem View.prepare {e : Nat → Nat} (v : View W n D b f) (p : Scores.Prepare 1 n D m E e) :
    ∃ g, View W m E b g := by
  induction p with
  | refl => exact ⟨_,v⟩
  | @step _ _ _ c u k j p cu un k1 pay ih =>
    obtain ⟨g,h⟩ := ih
    have : k = 0 := by omega
    subst k
    exact h.step cu un pay

theorem View.lower (v : View W n D b f) (p : Scores.Round 1 n D m E) :
    ∃ b' g, b' < b ∧ View W m E b' g := by
  obtain ⟨l,F,e,t,ml,rfl⟩ := p
  obtain ⟨g,h⟩ := v.prepare t
  exact ⟨g m,g,h.bd ml,fun _ _ a l => h.inc a (l.trans ml),fun a => h.inc a ml,
    fun a l => h.read a (l.trans ml)⟩

end OmegaY.PTO.Zero
#print axioms OmegaY.PTO.Zero.View.lower
