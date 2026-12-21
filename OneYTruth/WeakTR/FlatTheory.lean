import OneYTruth.WeakTR.SyntaxOf

/-! The syntactic flat theory permits no class parameters in a recursion body. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

inductive Law : Form → Prop where
  | refl (x) : Law (equ x x)
  | symm (x y) : Law ((equ x y).imp (equ y x))
  | trans (x y z) : Law ((equ x y).imp ((equ y z).imp (equ x z)))
  | test (t x y z w) :
    Law ((equ x y).imp ((equ z w).imp ((tst t x z).iff (tst t y w))))
  | mem (x y X) : Law ((equ x y).imp ((bit x X).iff (bit y X)))
  | occNum (x y X Z) : Law ((equ x y).imp ((occ Z x X).iff (occ Z y X)))
  | arithmetic {p : Formula} : p ∈ paBase → Law (F.numbers p)
  | natInd : Law (F.numbers (inductionOn lessIndex))
  | sets (i X) {p : Form} : Low p → ¬p.free .set X → Law (F.compre i X p)
  | recurs {p : Form} : Low p → (∀ i, p.free .ord i → i = 0) → Law (recursion p)

def axioms : Theory 0 1 1 := {φ | Law φ}

theorem all_real {b} {B : Diagram} (s : Models B (theory b)) : Models B axioms := by
  intro φ h
  change Law φ at h
  have v {p} (u : Ax b p) : B.valid p := s _ u
  cases h with
  | refl => exact v (.refl _)
  | symm => exact v (.symm _ _)
  | trans => exact v (.trans _ _ _)
  | test => exact v (.test _ _ _ _ _)
  | mem => exact v (.mem _ _ _)
  | occNum x y X Z =>
    intro w e
    exact v (.ext x y X X Z) w e (by simp [sameReal,Frame.holds])
  | arithmetic a => exact v (.arithmetic a)
  | natInd => exact v .natInd
  | sets _ _ l f => exact v (.sets _ _ l f)
  | recurs l e => exact v (.recurs l fun h => Nat.one_ne_zero (e 1 h))

theorem proper {p} (u : Law p) : Proper p := by
  cases u with
  | refl => exact proper_ax (c:=false) (.refl _)
  | symm => exact proper_ax (c:=false) (.symm _ _)
  | trans => exact proper_ax (c:=false) (.trans _ _ _)
  | test => exact proper_ax (c:=false) (.test _ _ _ _ _)
  | mem => exact proper_ax (c:=false) (.mem _ _ _)
  | occNum => exact (Low.imp (.equ ..) (Low.iff (.occ ..) (.occ ..))).proper
  | arithmetic a => exact proper_ax (c:=false) (.arithmetic a)
  | natInd => exact proper_ax (c:=false) .natInd
  | sets _ _ l f => exact proper_ax (c:=false) (.sets _ _ l f)
  | recurs l e => exact proper_ax (c:=false) (.recurs l fun h => Nat.one_ne_zero (e 1 h))

theorem law {B : Diagram} (s : Models B axioms) : Lawful (repack B) := by
  have l {p} (h : Law p) : B.valid p := s _ h
  refine ⟨⟨fun x => l (.refl x) Val.ident,fun {x y} => l (.symm x y) Val.ident,
    fun {x y z} => l (.trans x y z) Val.ident⟩,?_,?_,eq_equivalence,?_,
    Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,lt_trichotomy,fun x => ⟨_,Nat.lt_succ_self x⟩,?_⟩
  · intro t x y z w a b
    exact (F.holds_iff _ _ _ _).mp (l (.test t x y z w) Val.ident a b)
  · intro x y X a
    exact (F.holds_iff _ _ _ _).mp (l (.mem x y X) Val.ident a)
  · rintro x _ z _ rfl rfl
    rfl
  · intro _ u v a b e f g _
    have eq : u 0 = v 0 := f _
    have r := (F.holds_iff _ _ _ _).mp
      (l (.occNum (a.num 0) (b.num 0) (a.real 0) (u 0)) Val.ident (g 0))
    change atStage B (u 0) (a.num 0) (a.real 0) ↔ atStage B (v 0) (b.num 0) (b.real 0)
    rw [← eq,← e]
    exact r

structure Standard (B : Structure N R O) : Prop where
  sat : Satisfies B axioms
  eq : ∀ i j, B.eqN i j ↔ i = j

theorem normalize_flat {B : Diagram} (s : Models B axioms) : Standard (law s).norm := by
  refine ⟨?_,fun _ _ => Iff.rfl⟩
  intro p h
  exact ((law s).valid _).mpr
    (((repackMap B).valid (proper h)).mpr (s p h))

theorem pack {D : Type} (a : X) (g : X → D) {u : ℕ → X → D}
    (h : ∀ i, Term {g} (u i)) (l r : D) :
    ∃ (σ : ℕ → ℕ) (v : ℕ → D), v 1 = l ∧ v 2 = r ∧ (∀ i, σ i ≠ 1) ∧
      ∀ x i, update v 0 (g x) (σ i) = u i x := by
  classical
  let σ i := if u i = g then 0 else i+3
  let v i := if i = 1 then l else if i = 2 then r else u (i-3) a
  refine ⟨σ,v,by simp [v],by simp [v],fun i => ?_,fun x i => ?_⟩
  · unfold σ
    split <;> omega
  unfold σ
  split
  · rename_i e
    simp [e]
  next e =>
    obtain m|⟨b,t⟩ := h i
    · exact (e m).elim
    simp [v,t]

theorem fixed {D : Type} (a : X) {u : ℕ → X → D} (h : ∀ i, Term ∅ (u i))
    (i : ℕ) (x : X) : u i a = u i x := by
  obtain z|⟨_,e⟩ := h i
  · exact z.elim
  exact (e a).trans (e x).symm

namespace Standard
variable (s : Standard B)
include s

theorem comp (v : Val N R O) (i : ℕ) {p : Form} (h : Low p) :
    B.sets (fun n => B.holds {v with num := update v.num i n} p) := by
  obtain ⟨X,_,f⟩ := p.fresh .set 0
  have e := s.sat _ (Law.sets i X h f) v
  rw [F.compre,F.ex_set] at e
  obtain ⟨a,q⟩ := e
  refine ⟨a,funext fun n => propext ?_⟩
  have l := (F.holds_iff _ _ _ _).mp (q n)
  have u := F.fresh_set B {v with num := update v.num i n} a f
  simpa only [Frame.holds,Frame.atom,update_self,Frame.read] using l.trans u

variable [Nonempty O]
theorem setInd : Valid B.test B.sets (inductionOn lessIndex) :=
  (B.valid_numbers s.eq _).mp (s.sat _ Law.natInd)

theorem full : OmegaY.PTO.Gap.SetTree.Full B.test B.sets := by
  intro p x X f σ η a
  choose r hr using a
  have e : B.read ∘ r = η := funext hr
  let v : Val N R O := ⟨σ,r,fun _ => Classical.arbitrary O⟩
  have m := s.comp v x (Low.numbers p)
  refine ⟨_,m,Formula.real_all _ _ |>.mpr fun n => ?_⟩
  have u := B.numbers s.eq p {v with num := update σ x n}
  change B.holds {v with num := update σ x n} _ ↔
    p.Real B.test B.sets (update σ x n) (B.read ∘ r) at u
  rw [e] at u
  simp only [Formula.Real,Formula.real_imp,update_self,Formula.real_updateSet f]
  exact ⟨u.mp,u.mpr⟩

theorem base [Nonempty R] : ModelOf paBase B.test B.sets := by
  refine ⟨⟨_,B.admits (Classical.arbitrary R)⟩,?_⟩
  intro p t
  cases t with
  | number a => exact (B.valid_numbers s.eq _).mp (s.sat _ (Law.arithmetic a))
  | induction => exact s.setInd
  | comp _ f => exact s.full _ _ _ f

theorem arithmetic [Nonempty R] [Nonempty N] :
    Nonempty (OmegaY.PTO.Gap.SetTree.Arithmetic B.test B.sets) :=
  OmegaY.PTO.Gap.SetTree.arithmetic s.base s.full

omit [Nonempty O] in
theorem close [Nonempty N] {P : N → Prop} (d : Defined B (one N R O) P) : B.sets P := by
  obtain ⟨q,n,a,b,l,u,v,w,t⟩ := d
  let y := Classical.arbitrary N
  obtain ⟨f,m,_,_,_,e⟩ := pack y id u y y
  let σ : Names := ⟨f,id,id⟩
  let z : Val N R O := ⟨m,fun i => a i y,fun i => b i y⟩
  obtain ⟨S,h⟩ := s.comp z 0 (l.rename σ)
  refine ⟨S,h.trans (funext fun i => propext ?_)⟩
  rw [F.rename_spec]
  exact (Match.holds B q ⟨fun j _ => e i j,fun j _ => fixed y v j i,
    fun j _ => fixed y w j i⟩).trans (t _)

end Standard
#print axioms Standard.arithmetic
#print axioms Standard.close
end Flat

end OneY.WeakTR.Source
