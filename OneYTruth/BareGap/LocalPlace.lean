import OneYTruth.BareGap.LocalCheck

/-! Place a certified calculation using only entries present in the current level. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

open RowMatrix
open RowRec (clause)

variable {s : X → Addr H r}

theorem live (d : ℕ) (v : Var H Γ s) :
    Def H Γ (fun x => Live d (s x)) := by
  exact v.split (P := fun x j => j.val < d ∧ (s x).digits 0 < (s x).target ∨
    d ≤ j.val ∧ (s x).digits 0 = a H) fun j =>
      ((Def.constProp H (j.val < d)).and (Eval.axis_lt (v.digits 0) v.target)).or
      ((Def.constProp H (d ≤ j.val)).and (Eval.axis_eq (v.digits 0) (Eval.constAxis _)))

theorem mask_knows {w : X → MatrixState H r} (d : ℕ) (h : Knows H Γ w) :
    Knows H Γ (fun x => maskRows d (w x)) := by
  intro Y Δ π m s x v u
  exact (live d v).and (h _ m v u)

open Parse (Inside inner)

theorem placement {S : Type} {Γ : Set (S × U → U)} {B : S × U → Prop}
    (w : Def H Γ B) (s : S) (a b d t : U) (tr : Head.Trans V a)
    (par : ∀ u, Safe H u → Mem V u a)
    (av : BoundedDef.Available V Γ s a)
    (row : Truth.RowTest V a d t) (step : Levels.Def V (Truth.tests V) b a d t) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ B (s,z) := by
  classical
  obtain ⟨φ,m,e,term,read⟩ := w
  let v : Inside V a := ⟨H.omega,par _ (.old H.shared)⟩
  have ok (i) : ∃ p : Inside V a, i < width φ →
      (∀ x, e i (s,x) = x) ∨ (∀ x, e i (s,x) = p.val) := by
    rcases term i with h|⟨u,l,h⟩
    · rcases av _ h with h|⟨u,y,h⟩
      · exact ⟨v,fun _ => .inl h⟩
      exact ⟨⟨_,y⟩,fun _ => .inr h⟩
    exact ⟨⟨u,par u l⟩,fun _ => .inr fun _ => h _⟩
  choose p hp using ok
  let ρ := fun (x : Inside V a) i => if ∀ z, e i (s,z) = z then x else p i
  obtain ⟨g,r,k⟩ := Truth.comprehension H row step ρ p (q := φ) (by
    intro i l
    by_cases h : ∀ z, e i (s,z) = z
    · exact .inl fun _ => if_pos h
    exact .inr fun _ => if_neg h) (BoundedDef.matrix m)
  have test (x : Inside V a) : EdgeCode.Sat (inner V a) φ (ρ x) ↔ B (s,x.val) := by
    let u : Inside V a ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    apply Iff.trans (m.absolute u (T := V) (fun _ _ => Iff.rfl)
      (fun y z m => ⟨⟨z,tr _ y.property _ m⟩,rfl⟩)
      (ρ := u ∘ ρ x) (E := fun _ => True) (θ := fun _ _ => False) (fun _ => rfl))
    refine Iff.trans ?_ (read (s,x.val))
    apply (Ren.identity φ).transfer _ (fun _ _ => rfl)
    intro i l
    change (ρ x i).val = e i (s,x.val)
    unfold ρ
    split
    · next h => exact (h _).symm
    next h => exact ((hp _ (BoundedDef.free_lt l)).resolve_left h _).symm
  refine ⟨g,r,fun z => (k z).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,t⟩; exact ⟨x.property,(test _).mp t⟩
  exact fun ⟨l,r⟩ => ⟨⟨z,l⟩,rfl,(test ⟨z,l⟩).mpr r⟩


variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem pass_small {w : X → MatrixState H r} {t : X → Addr H r} (d : ℕ)
    (h : Knows H Γ w) (v : Var H Γ t) : Def H Γ (fun x => Pass d A (w x) (t x)) := by
  refine allIndex ?_
  intro Y Δ π m s l
  refine (live d l).imp ((l.le (v.comp m)).imp (allAxis ?_))
  intro Z Λ ρ n y k
  exact (h _ (m.trans n) (l.comp n) k).iff
    (clause_small P D (mask_knows d (h.comp (m.trans n))) (l.comp n) k)

theorem pool_knows {u : X → U} (d : ℕ) (t : Term H Γ u) :
    Knows H Γ (fun w => pool d A (u w) (r := r)) := by
  intro Y Δ π m s x b e
  have l := Map.fst H Δ (id : U → U)
  have a : Knows H (up Δ id) (fun w => fetch d A (r := r) w.2) :=
    fetch_small d A (Term.snd H _ _)
  exact exists_mem (m.term t)
    ((pass_small P D d (w := fun w : Y × U => fetch d A w.2) @a (b.comp l)).and
      (a _ (Map.refl H _) (b.comp l) (l.point e)))


def Write (d : ℕ) (A : Raw (Tests V)) (t : Addr H r) (u z : U) :=
  ∃ s, Live d s ∧ s ≤ t ∧ ∃ x, Record d A z s x ∧
    clause A (maskRows d (pool d A u)) s x

theorem write_small (d : ℕ) {u z : X → U} (b : Var H Γ s)
    (t : Term H Γ u) (a : Term H Γ z) :
    Def H Γ (fun w => Write d A (s w) (u w) (z w)) := by
  refine exIndex ?_
  intro Y Δ π m y e
  refine (live d e).and ((e.le (b.comp m)).and (exAxis ?_))
  intro Z Λ ρ n x l
  let v := m.trans n
  exact (record_small d A (v.term a) (e.comp n) l).and
    (clause_small P D (mask_knows (w := fun i : Z => pool d A (u (π (ρ i))) (r := r)) (Γ := Λ)
      d (pool_knows P D d (v.term t))) (e.comp n) l)

theorem write_graph (h : letI := numOrder H; KeyDecode.Numbers A)
    (d : ℕ) (s : Addr H r) (u a b v t : U) (tr : Head.Trans V a)
    (par : ∀ z, Safe H z → Mem V z a) (l : Mem V u a)
    (row : Truth.RowTest V a v t) (step : Levels.Def V (Truth.tests V) b a v t) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ Write d A s u z := by
  letI := numOrder H
  let Θ := RowRec.ctx H A 1 r
  have c : Var H Θ (fun x => x.1.1) := by
    refine ⟨Eval.axis (.inl (.inl (.inr (.inr (.inl rfl))))),?_,
      fun i => Eval.axis (.inl (.inr ⟨i,rfl⟩))⟩
    intro j
    have l : Term H Θ (fun x => num A x.1.1.band.val) :=
      .inl (.inl (.inr (.inr (.inr rfl))))
    exact (Def.eq l (Term.const H (.old (H.num_old (Sentence.num A j.val))))).congr fun _ =>
      ⟨fun e => Fin.ext (h.numerals.injective (Subtype.ext e)),fun e =>
        congrArg (fun i : Fin r => num A i.val) e⟩
  have t : Term H Θ (fun x => x.1.2) := .inl (.inl (.inr (.inl rfl)))
  have z : Term H Θ Prod.snd := .inl (.inl (.inl rfl))
  exact placement (write_small P D d c t z) (s,u) _ _ _ _ tr par
    (RowRec.available tr (par _ .height) (par _ (.old H.shared)) l) row step

#print axioms write_graph
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
