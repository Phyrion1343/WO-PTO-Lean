import OneYTruth.Gap.BoundedSep
import OneYTruth.Gap.DiagramRows

/-!
# Bounded computation of numerical addresses and labels

Graphs are represented by bounded formulas with one extra output
variable. Substitution uses a bounded existential over the codomain.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

def Eval (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (e : Y → U) (f : X → Y) :=
  Def V (up Γ e) (fun z => f z.1 = z.2)

abbrev Calc (_H : HeadData V) (Γ : Set (X → U)) (f : X → Num V) :=
  Eval V Γ (fun n : Num V => n.val) f

abbrev Point (H : HeadData V) (Γ : Set (X → U)) (f : X → Axis H) :=
  Eval V Γ Axis.val f

abbrev nat (i : Num V) := i.val
abbrev old (i : Old V) := i.val

namespace Eval
variable {e : Y → U} {f : X → Y} {b : U} {g : Z → X} {Θ : Set (Z → U)}

theorem of_term (inj : Injective e) (t : Term Γ (fun x => e (f x))) : Eval V Γ e f :=
  (Def.eq (t.fst e) (Term.snd Γ e)).congr fun _ => inj.eq_iff

theorem comp (p : Eval V Γ e f) (g : Z → X) (inc : ∀ t ∈ Γ, Term Θ (t ∘ g)) :
    Eval V Θ e (f ∘ g) := by
  refine Def.comp (Δ := up Θ e) p (fun z : Z × Y => (g z.1,z.2)) ?_
  rintro _ (rfl|⟨t,rfl⟩)
  · exact Term.snd _ _
  exact (inc _ t.property).fst _

theorem fst (p : Eval V Γ e f) (c : Z → U) : Eval V (up Γ c) e (fun z => f z.1) :=
  p.comp Prod.fst (fun t h => (show Term Γ t from .inl h).fst c)

theorem bind (p : Eval V Γ e f) (bound : ∀ v, Mem V v b ↔ ∃ y, e y = v)
    {S : X × Y → Prop} (q : Def V (up Γ e) S) :
    Def V Γ (fun x => S (x,f x)) :=
  ((Def.and p q).ex bound).congr fun _ => by simp

theorem useNum {a : X → Num V} (p : Calc H Γ a)
    {S : X × Num V → Prop} (q : Def V (up Γ nat) S) :
    Def V Γ (fun x => S (x,a x)) :=
  bind p (numbers H) q

theorem useAxis {a : X → Axis H} (p : Point H Γ a)
    {S : X × Axis H → Prop} (q : Def V (up Γ Axis.val) S) :
    Def V Γ (fun x => S (x,a x)) := by
  obtain ⟨_,d⟩ := RowMatrix.digit_bound H
  exact bind p (axes H d) q

theorem number {a : X → Num V} (H : HeadData V) (t : Term Γ (fun x => (a x).val)) :
    Calc H Γ a := of_term Subtype.val_injective t

theorem axis {a : X → Axis H} (t : Term Γ (fun x => (a x).val)) :
    Point H Γ a := of_term Axis.injective t

theorem num_lt {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    letI := numOrder H
    Def V Γ (fun x => a x < b x) := by
  letI := numOrder H
  exact useNum p (useNum (H := H) (q.fst nat)
    (Def.mem ((Term.snd Γ nat).fst nat) (Term.snd _ nat)))

theorem axis_lt {a b : X → Axis H} (p : Point H Γ a) (q : Point H Γ b) :
    Def V Γ (fun x => a x < b x) :=
  useAxis p (useAxis (q.fst Axis.val)
    (Def.mem ((Term.snd Γ Axis.val).fst Axis.val) (Term.snd _ Axis.val)))

theorem axis_eq {a b : X → Axis H} (p : Point H Γ a) (q : Point H Γ b) :
    Def V Γ (fun x => a x = b x) :=
  useAxis q p

theorem num_eq {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    Def V Γ (fun x => a x = b x) :=
  useNum q p

theorem binary {op : Num V → Num V → Num V} (d : PairGraph.Defines H op)
    {a b c : X → Num V} (p : Term Γ (fun x => (a x).val)) (q : Term Γ (fun x => (b x).val))
    (r : Term Γ (fun x => (c x).val)) : Def V Γ (fun x => op (a x) (b x) = c x) := by
  let σ := fun i (x : X) => if i = 0 then NatPlus.wObj H else
    if i = 1 then PairGraph.oldNum H (a x) else
    if i = 2 then PairGraph.oldNum H (b x) else PairGraph.oldNum H (c x)
  have ok (i : ℕ) : Term Γ (fun x => (σ i x).val) := by
    unfold σ
    split_ifs
    · exact Term.const _
    all_goals first | exact p | exact q | exact r
  exact (Def.head H (d.small 0 1 2 3) σ ok).congr fun x =>
    d.spec 0 1 2 3 _ (a x) (b x) (c x) rfl rfl rfl rfl

theorem op {op : Num V → Num V → Num V} (d : PairGraph.Defines H op)
    {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    Calc H Γ (fun x => op (a x) (b x)) := by
  let Θ := up Γ (nat (V := V))
  exact useNum (H := H) (p.fst nat) (useNum (H := H) ((q.fst nat).fst nat)
    (binary d ((Term.snd Θ nat).fst nat) (Term.snd _ nat)
      (((Term.snd Γ nat).fst nat).fst nat)))

theorem constant (H : HeadData V) (a : Num V) : Calc H Γ (fun _ => a) :=
  number H (Term.const _)

theorem constAxis (a : Axis H) : Point H Γ (fun _ => a) :=
  axis (Term.const _)

theorem cons (d : PairGraph.Defines H A.pair)
    {a : Fin k → X → Num V} {b : X → Num V}
    (p : ∀ i, Calc H Γ (a i)) (q : Calc H Γ b) :
    Calc H Γ (fun x => FiniteBits.cons A k (fun i => a i x) (b x)) := by
  induction k with
  | zero => exact q
  | succ k ih => exact op d (p 0) (ih (a := fun i => a i.succ) (fun i => p i.succ))

end Eval

#print axioms Eval.op
end OmegaY.PTO.Gap.Thin.BoundedDef
