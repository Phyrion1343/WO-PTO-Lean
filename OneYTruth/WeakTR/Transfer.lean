import OneYTruth.WeakTR.Reading

/-! Change of names, including the quotient of the number sort. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {N R C N' R' C' : Type} {B : Structure N R C} {A : Structure N' R' C'}

def Proper : Form → Prop
  | .atom (.call _ u a) => u 0 = a.ord 0
  | .atom (.same ..) | .atom (.below ..) | .atom (.legal ..) | .atom (.past ..) => False
  | .atom _ => True
  | .imp p q => Proper p ∧ Proper q
  | .all _ _ p => Proper p

theorem Low.proper {p : Form} (l : Low p) : Proper p := by
  induction l with
  | imp _ _ l r => exact ⟨l,r⟩
  | num _ _ ih | real _ _ ih => exact ih
  | occ => rfl
  | _ => trivial

theorem proper_numbers (p : Formula) : Proper (F.numbers p) := by
  induction p <;> simp_all [F.numbers,Proper,F.ex,F.neg,F.bot,F.both]

theorem proper_ax {c : Bool} {p : Form} (a : Ax c p) : Proper p := by
  cases a with
  | arithmetic | natInd => exact proper_numbers _
  | sets _ _ l _ | classes _ _ _ l _ | recurs l _ =>
    simp [F.compre,collect,recursion,history,wellOrder,chain,founded,edge,F.ex,F.iff,F.either,
      F.both,F.neg,F.bot,occ,equ,bit,tst,Proper,l.proper]
  | _ =>
    simp [globalOrder,realLinear,realFounded,precedes,joinReal,sameReal,F.ex,F.iff,F.either,
      F.both,F.neg,F.bot,occ,equ,bit,tst,Proper]

structure Cover (B : Structure N R C) (A : Structure N' R' C') where
  n : N → N'
  r : R → R'
  c : C → C'
  sn : Surjective n
  sr : Surjective r
  sc : Surjective c
  num : ∀ x y, A.eqN (n x) (n y) ↔ B.eqN x y
  test : ∀ t x y, A.test t (n x) (n y) ↔ B.test t x y
  mem : ∀ i X, A.mem (n i) (r X) ↔ B.mem i X
  stage : ∀ Z i X, atStage A (c Z) (n i) (r X) ↔ atStage B Z i X

namespace Cover
variable (e : Cover B A)
def map (v : Val N R C) : Val N' R' C' := ⟨e.n ∘ v.num,e.r ∘ v.real,e.c ∘ v.ord⟩

theorem onto : Surjective e.map := by
  rintro ⟨f,g,h⟩
  obtain ⟨s,a⟩ := e.sn.hasRightInverse
  obtain ⟨t,b⟩ := e.sr.hasRightInverse
  obtain ⟨u,d⟩ := e.sc.hasRightInverse
  exact ⟨⟨s ∘ f,t ∘ g,u ∘ h⟩,by
    simp [map,Function.comp_def,show ∀ x, e.n (s x) = x from a,
      show ∀ x, e.r (t x) = x from b,show ∀ x, e.c (u x) = x from d]⟩

theorem atom (a : Atom 0 1 1) (p : Proper (.atom a)) (v : Val N R C) :
    A.atom (e.map v) a ↔ B.atom v a := by
  cases a with
  | bot => rfl
  | numEq => exact e.num _ _
  | test => exact e.test _ _ _
  | mem => exact e.mem _ _
  | call j u a =>
    have h : ∀ f : Fin 1 → ℕ, f = (fun _ => f 0) :=
      fun f => funext fun i => congrArg f (Subsingleton.elim i _)
    have k : a.ord = fun _ => u 0 :=
      (h _).trans (funext fun _ => (show u 0 = a.ord 0 from p).symm)
    rw [Subsingleton.elim j (0 : Fin 1)]
    have eq : a = ⟨fun _ => a.num 0,fun _ => a.real 0,fun _ => u 0⟩ := by
      cases a with
      | mk f g z =>
        exact (congrArg₂ (fun x y => Args.mk x y z) (h f) (h g)).trans (congrArg (Args.mk _ _) k)
    rw [eq,h u]
    exact e.stage (v.ord (u 0)) (v.num (a.num 0)) (v.real (a.real 0))
  | _ => exact False.elim p

theorem holds {p : Form} (h : Proper p) (v : Val N R C) :
    A.holds (e.map v) p ↔ B.holds v p := by
  induction p generalizing v with
  | atom a => exact e.atom _ h v
  | imp _ _ l r => exact imp_congr (l h.1 v) (r h.2 v)
  | all s x p ih =>
    cases s <;> rw [Frame.holds,Frame.holds]
    · rw [e.sn.forall]
      exact forall_congr' fun y => by
        simpa only [map,comp_update] using ih h {v with num := update v.num x y}
    · rw [e.sr.forall]
      exact forall_congr' fun y => by
        simpa only [map,comp_update] using ih h {v with real := update v.real x y}
    · rw [e.sc.forall]
      exact forall_congr' fun y => by
        simpa only [map,comp_update] using ih h {v with ord := update v.ord x y}

include e in
theorem valid {p : Form} (h : Proper p) : A.valid p ↔ B.valid p := by
  unfold Frame.valid
  rw [e.onto.forall]
  exact forall_congr' (e.holds h)
end Cover
#print axioms Cover.holds

end OneY.WeakTR.Source
