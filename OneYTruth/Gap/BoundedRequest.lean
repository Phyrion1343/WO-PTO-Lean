import OneYTruth.Gap.BoundedRows

/-!
# A bounded definition of the entire reflection step

Quantifying over one old graph and two members of ω ranges over
exactly the coded attempts, including diagrams of nonstandard widths.
The reference profile may contain arbitrary old ordinal digits and
top markers.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable [LinearOrder (Num V)] {n : X → Num V} {g : X → Old V}
    {f : ∀ x, Tuple (n x) (Axis H)} {u : ∀ x, Ix (n x)}
    {s : ∀ x, Form k (n x)} {b : X → Axis H}

variable (ord : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)
    (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (rep : RowMatrix.Represents H A T R)
    {d : X → Num V} {q : X → Key k (Axis H)}

namespace Def

omit [LinearOrder (Num V)] in
theorem existsNum {S : X → Num V → Prop} (H : HeadData V)
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : Z → Num V, Term Θ (fun z => (y z).val) → Def V Θ (fun z => S (π z) (y z))) :
    Def V Γ (fun x => ∃ y, S x y) :=
  (p Prod.fst (Map.fst Γ nat) Prod.snd (Term.snd _ _)).ex (numbers H)

include ord P D rep

theorem hasFailure (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l v : X → Axis H} (y : Point H Γ l) (u : Point H Γ v) :
    Def V Γ (fun x => ∃ m : Num V, ∃ E f, Low f (v x) ∧
      Failed (TupleCode.language H (DiagramCode.Coded A)) R
        (b x) (InternalHull.Price j (q x)) (l x) (n := m) E f) := by
  have h : Def V Γ (fun x => ∃ m d : Num V, ∃ f, Coded H m f ∧ Low f (v x) ∧
      Failed (TupleCode.language H (DiagramCode.Coded A)) R
        (b x) (InternalHull.Price j (q x)) (l x) (DiagramCode.decode A m d) f) := by
    refine existsNum H ?_
    intro Z Θ π t m a
    refine existsNum H ?_
    intro W Λ ρ z d c
    refine some_tuple ord (z.term a) ?_
    intro E Φ σ o g f r
    let p := t.trans (z.trans o)
    exact (low ord r (p.point u)).and
      (failed ord P D rep r (o.term c) (p.point e) j (w.comp p) (p.point y))
  apply h.congr
  intro x
  constructor
  · rintro ⟨m,d,f,_,l,h⟩
    exact ⟨m,_,f,l,h⟩
  rintro ⟨m,E,f,l,h⟩
  obtain ⟨d,rfl⟩ := (DiagramCode.enumeration A m E).mp h.1
  exact ⟨m,d,f,h.2.1.code,l,h⟩

theorem request (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def V Γ (fun x => InternalHull.Request (TupleCode.language H (DiagramCode.Coded A)) R
        (InternalHull.Price j (q x)) (l x) (b x)) := by
  apply (hasFailure ord P D rep e j w y e).neg.congr
  intro x
  constructor
  · intro h
    by_contra a
    obtain ⟨m,E,f,k⟩ := InternalHull.failure a
    exact h ⟨m,E,f,k.2.1.low,k⟩
  rintro req ⟨m,E,f,_,ok,holds,sub,bad⟩
  exact bad (req m E ok f holds sub)

omit ord P D rep [LinearOrder (Num V)] in
theorem fits (w : KeyVar H Γ q) (y : Point H Γ b) :
    Def V Γ (fun x => PTO.Fits (q x) (b x)) := by
  have le (i j : Fin k) : Def V Γ (fun x => q x i ≤ q x j) := by
    apply (Eval.axis_lt (w.part j) (w.part i)).neg.congr
    intro x
    rw [Axis.lt_iff,place_val,place_val,DiagramCode.mark_lt (w.valid _ _),not_lt]
  have mon : Def V Γ (fun x => Monotone (fun i => q x i)) := by
    apply (finite H.height (fun i => finite H.height (fun j =>
      (constProp H.height (i ≤ j)).imp (le i j)))).congr
    exact fun x => ⟨fun f i j => f i j, fun f _ _ l => f l⟩
  refine mon.and (finite H.height ?_)
  intro i
  apply ((Eval.axis_eq (w.part i) (Eval.constAxis (a H))).or
    (Eval.axis_lt y (w.part i)).neg).congr
  intro x
  have v := w.valid x i
  generalize q x i = u at v ⊢
  cases u with
  | top => simp [place]
  | coe z =>
    have l := (v z rfl).ne
    simp [place,l]

theorem clause (e : Point H Γ b) (j : Fin r) (w : KeyVar H Γ q)
    {l : X → Axis H} (y : Point H Γ l) :
    Def V Γ (fun x => l x < b x ∧ PTO.Fits (q x) (l x) ∧
      InternalHull.Request (TupleCode.language H (DiagramCode.Coded A)) R
        (InternalHull.Price j (q x)) (l x) (b x)) :=
  (Eval.axis_lt y e).and ((fits w y).and (request ord P D rep e j w y))

end Def
#print axioms Def.hasFailure
#print axioms Def.clause
end OmegaY.PTO.Gap.Thin.BoundedDef
