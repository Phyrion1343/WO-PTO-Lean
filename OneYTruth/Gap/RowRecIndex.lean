import OneYTruth.Gap.RowParams
import OneYTruth.Gap.OracleRows
import OneYTruth.Gap.PacketNest

/-!
# Lexicographic addresses of internally finite reflection steps

The target ordinal is the leading coordinate, followed by a band and
then the formal price. The last possible ordinary ordinal digit is
strictly below the old height, so the height codes a top marker.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

structure Index (H : HeadData V) (k r : ℕ) where
  target : Axis H
  band : Fin r
  digits : Fin k → Axis H

variable {s t : Index H k r}

noncomputable def restore (x : Axis H) : WithTop (Axis H) :=
  if x = a H then ⊤ else ↑x

theorem restore_valid (x : Axis H) : ValidDigit H (restore x) := by
  unfold restore
  split
  · exact fun _ e => (WithTop.coe_ne_top e.symm).elim
  next h => exact fun _ e => WithTop.coe_injective e ▸ ((le_height H x).lt_of_ne h)

theorem place_restore (x : Axis H) : place H (restore x) = x := by
  unfold restore; split
  · next e => exact e.symm
  rfl

theorem restore_place {x : WithTop (Axis H)} (v : ValidDigit H x) : restore (place H x) = x :=
  mark_inj (restore_valid _) v ((place_val _ _).symm.trans
    ((congrArg Axis.val (place_restore _)).trans (place_val _ _)))

noncomputable def key (s : Index H k r) : Key k (Axis H) :=
  toLex fun i => restore (s.digits i)

noncomputable def price (s : Index H k r) := InternalHull.Price s.band (key s)

theorem valid (s : Index H k r) (i : Fin k) : ValidDigit H (key s i) := restore_valid _

def encode (b : Axis H) (j : Fin r) (q : Key k (Axis H)) : Index H k r :=
  ⟨b,j,fun i => place H (q i)⟩

theorem key_encode {q : Key k (Axis H)} (b : Axis H) (j : Fin r)
    (v : ∀ i, ValidDigit H (q i)) : key (encode b j q) = q := by
  apply ofLex.injective
  exact funext fun i => restore_place (v i)

theorem encode_key (s : Index H k r) : encode s.target s.band (key s) = s := by
  cases s
  exact congrArg (Index.mk _ _) (funext fun _ => place_restore _)

noncomputable def position (s : Index H k r) := toLex (s.target,price s)

theorem pos_inj : Injective (position (H := H) (k := k) (r := r)) := by
  intro s t h
  obtain ⟨y,q⟩ := Prod.mk.inj (toLex.injective h)
  obtain ⟨j,e⟩ := Prod.mk.inj (toLex.injective q)
  exact (encode_key s).symm.trans ((show encode s.target s.band (key s) =
    encode t.target t.band (key t) by rw [y,j,e]).trans (encode_key t))

noncomputable instance : LinearOrder (Index H k r) := LinearOrder.lift' position pos_inj

theorem earlier : s < t ↔ s.target < t.target ∨ s.target = t.target ∧ price s < price t :=
  Prod.Lex.lt_iff

theorem same (s : Index H k r) : encode s.target s.band (key s) = s := encode_key _

structure Var (H : HeadData V) (Γ : Set (X → U)) (s : X → Index H k r) : Prop where
  target : Point H Γ (fun x => (s x).target)
  band : ∀ j, Def V Γ (fun x => (s x).band = j)
  digits : ∀ i, Point H Γ (fun x => (s x).digits i)

namespace Var
variable {s t : X → Index H k r}
theorem comp (c : Var H Γ s) {π : Y → X} (m : Map Δ Γ π) : Var H Δ (s ∘ π) :=
  ⟨m.point c.target,fun j => (c.band j).comp π m,fun i => m.point (c.digits i)⟩

theorem keyVar (c : Var H Γ s) : KeyVar H Γ (fun x => key (s x)) :=
  ⟨fun _ => valid _,fun i => by
    change Point H Γ (fun x => place H (restore ((s x).digits i)))
    simpa only [place_restore] using (c.digits i)⟩

theorem of_key (j : Fin r) {q : X → Key k (Axis H)} {b : X → Axis H}
    (c : KeyVar H Γ q) (e : Point H Γ b) :
    Var H Γ (fun x => encode (b x) j (q x)) :=
  ⟨e,fun i => Def.constProp H.height (j = i),c.part⟩

theorem const (s : Index H k r) : Var H Γ (fun _ => s) :=
  ⟨Eval.constAxis _,fun i => Def.constProp H.height (s.band = i),fun _ => Eval.constAxis _⟩

theorem split (c : Var H Γ s) {P : X → Fin r → Prop} (h : ∀ j, Def V Γ (fun x => P x j)) :
    Def V Γ (fun x => P x (s x).band) :=
  (Def.any H.height (fun j => (c.band j).and (h j))).congr fun _ => by simp

theorem lt (c : Var H Γ s) (d : Var H Γ t) : Def V Γ (fun x => s x < t x) := by
  have q : Def V Γ (fun x => price (s x) < price (t x)) := by
    exact c.split (P := fun x i => InternalHull.Price i (key (s x)) < price (t x)) fun i =>
      d.split (P := fun x j => InternalHull.Price i (key (s x)) < InternalHull.Price j (key (t x)))
        (fun j => c.keyVar.earlier d.keyVar i j)
  exact ((Eval.axis_lt c.target d.target).or
    ((Eval.axis_eq c.target d.target).and q)).congr fun _ => earlier.symm

theorem le (c : Var H Γ s) (d : Var H Γ t) : Def V Γ (fun x => s x ≤ t x) :=
  (d.lt c).neg.congr fun _ => not_lt

theorem eq (c : Var H Γ s) (d : Var H Γ t) : Def V Γ (fun x => s x = t x) :=
  ((c.le d).and (d.le c)).congr fun _ => le_antisymm_iff.symm
end Var

theorem allAxis {P : X → Axis H → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ b : Y → Axis H, Point H Δ b → Def V Δ (fun y => P (π y) (b y))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  obtain ⟨_,u⟩ := digit_bound H
  exact (p Prod.fst (Map.fst Γ Axis.val) Prod.snd (Eval.axis (Term.snd _ _))).all (axes H u)

theorem exAxis {P : X → Axis H → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ b : Y → Axis H, Point H Δ b → Def V Δ (fun y => P (π y) (b y))) :
    Def V Γ (fun x => ∃ y, P x y) :=
  (allAxis (P := fun x y => ¬P x y) fun π m b c => (p π m b c).neg).neg.congr fun _ => by simp

theorem allIndex {P : X → Index H k r → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ s : Y → Index H k r, Var H Δ s → Def V Δ (fun y => P (π y) (s y))) :
    Def V Γ (fun x => ∀ s, P x s) := by
  have q : Def V Γ (fun x => ∀ b j d, P x ⟨b,j,d⟩) := by
    refine allAxis ?_
    intro Y Δ π m b c
    refine Def.finite H.height ?_
    intro j
    obtain ⟨_,u⟩ := digit_bound H
    refine Def.vectors (axes H u) (fun _ (a : Axis H) => a) ?_ ?_
    · exact (Def.constProp H.height True).congr fun _ => by simp
    intro Z Θ ρ n d l
    exact p _ (m.trans n) (fun z => ⟨b (ρ z),j,d z⟩)
      ⟨n.point c,fun i => Def.constProp H.height (j = i),fun i => Eval.axis (l i)⟩
  exact q.congr fun _ => ⟨fun h s => h s.target s.band s.digits,fun h _ _ _ => h _⟩

theorem exIndex {P : X → Index H k r → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ s : Y → Index H k r, Var H Δ s → Def V Δ (fun y => P (π y) (s y))) :
    Def V Γ (fun x => ∃ s, P x s) :=
  (allIndex (P := fun x y => ¬P x y) fun π m b c => (p π m b c).neg).neg.congr fun _ => by simp

#print axioms allIndex
#print axioms Var.lt
end OmegaY.PTO.Gap.Thin.RowRec
