import OneYTruth.Gap.NameEquation
import OneYTruth.Gap.NameCopy

/-! Late names are pairs of a formula code and a word of parameters.
The additional variable goes in the last slot as in the internal
syntax of the certificates. Malformed parameters name the empty set. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function OldSyntax NameCode BoundedDef
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    {M : Model H k S P} {D : Copy C M.head}
    {i : Index H k} {n m d j : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {v w x y z : S.Obj} {Γ : Set (X → U)}

def LateChild (H : HeadData V) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) (a : Old V) (y : Symbol H k) :=
  y.1 < i ∧ ∃ n f g, Graph.Pair (part V) a f g ∧ ListOf H i n g ∧
    Well (part V) f (pos H (bump H n)) ∧
    ∃ q, Push H g n y q ∧ Sat H i R (bump H n) f q

def NameRead (S : Names.System (Index H k) (Symbol H k)) {P : ℕ → S.Obj → S.Obj → Prop}
    (C : Coding H P) :=
  ∀ {X : Type} {Γ : Set (X → U)} (x : X → Symbol H k),
    Input H Γ (fun a => (x a).1) → Term Γ (fun a => (x a).2.val) →
      C.Computed Γ (fun a => S.name (x a))

def SatRead (H : HeadData V) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (n : X → Num V) (f g : X → Old V),
    Term Γ (fun x => (n x).val) → Term Γ (fun x => (f x).val) → Term Γ (fun x => (g x).val) →
      Def V Γ (fun x => Sat H i R (n x) (f x) (g x))

abbrev Realizes (S : Names.System (Index H k) (Symbol H k)) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) :=
  Computes H i (fun x y => S.name x = S.name y) (fun x y => S.mem (S.name x) (S.name y)) R

variable (D)
def send (a : Old V) : S.Obj := (D.e a).val
def slot (n : Num V) : S.Obj := send D (pos H n)

theorem send_inj : Injective (send D) := Subtype.val_injective.comp D.e.injective

theorem slot_inj : Injective (slot D) := (send_inj D).comp pos_inj

theorem finite_iff (a : Old V) : Val.Finite (part V) a ↔ Val.Finite P (send D a) := by
  refine Iff.trans ?_ ((Parse.Bound.includeHead M.head).finite (D.e a))
  let σ := fun _ : ℕ => a
  exact (Val.finite_real 0).symm.trans ((equivalent (Val.finite_matrix 0) D.e D.mem σ).trans
    (Val.finite_real 0))

def passage : Parse.Passage (part V) P where
  e := ⟨send D,send_inj D⟩
  mem := D.mem
  down a z h := by
    obtain ⟨b,e⟩ := D.e.surjective ⟨z,M.head.closed (D.e a).property h⟩
    exact ⟨b,congrArg Subtype.val e⟩
  finite := finite_iff D

theorem finite (n : Num V) : Val.Finite P (slot D n) :=
  (finite_iff D (pos H n)).mp fun w h =>
    H.omega_head.2 w h _ ((H.numbers _).mp n.property)

theorem slot_of_finite (h : Val.Finite P z) : ∃ n, slot D n = z := by
  obtain ⟨a,e⟩ := D.e.surjective ⟨z,M.head.closed M.head.shared (h _ M.head.least.1)⟩
  have l : send D a = z := congrArg Subtype.val e
  have q := (finite_iff D a).mpr (l.symm ▸ h)
  exact ⟨⟨a.val,(H.numbers _).mpr (q _ H.omega_head.1)⟩,l⟩

theorem slot_next (n : Num V) : Check.Succ P (slot D n) (slot D (bump H n)) :=
  ((passage D).succ _ _).mp (pos_bump H n)

theorem slot_member (l : Mem P z (slot D n)) : ∃ j, slot D j = z ∧ cast H j < cast H n := by
  obtain ⟨u,e⟩ := (passage D).down (pos H n) z l
  obtain ⟨j,rfl,q⟩ := pos_mem H _ (((passage D).mem u _).mpr (e.symm ▸ l))
  exact ⟨_,e,q⟩

theorem slot_lt (j n : Num V) : cast H j < cast H n ↔ Mem P (slot D j) (slot D n) :=
  (passage D).mem (pos H j) (pos H n)

theorem code_of_well (h : Well P x (slot D n)) :
    ∃ f, send D f = x ∧ Well (part V) f (pos H n) := by
  obtain ⟨a,b,e,t,l⟩ := Parse.well_old M.head h
  obtain ⟨f,rfl⟩ := D.e.surjective a
  obtain rfl : b = D.e (pos H n) := Subtype.ext t
  let σ := fun j : ℕ => if j = 0 then f else pos H n
  exact ⟨f,e,(Parse.well_real 0 1).mp ((equivalent (Parse.well_matrix 0 1) D.e D.mem σ).mpr
    ((Parse.well_real 0 1).mpr l))⟩

theorem send_well (h : Well (part V) f (pos H n)) :
    Well P (send D f) (slot D n) := (passage D).well_up h

theorem num_alt (H : HeadData V) (n : Num V) : n = zNum H ∨ ∃ j, n = bump H j := by
  rcases Val.Bounded.decompose H ((H.numbers _).mp n.property) with emp|⟨t,l,s⟩
  · exact .inl (pos_inj (H:=H) (Image.ext H.model fun v =>
      iff_of_false (emp v.val) (empty H v)))
  obtain ⟨j,e,_⟩ := pos_mem H n (x:=⟨t,H.closed (pos H n).property l⟩) l
  refine .inr ⟨j,pos_inj (H:=H) (Image.ext H.model fun v => ?_)⟩
  rw [pos_bump,e]
  exact (s v.val).trans (or_congr Iff.rfl ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)

#print axioms code_of_well
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
