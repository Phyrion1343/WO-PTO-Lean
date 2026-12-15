import OneYTruth.BareGap.Register

/-! # Coherence of mixed endpoint calculations
A calculation may expose only an initial segment of the rows. Its
representation is irrelevant off that segment. The clipped lookup
also prevents a numerical tag being mistaken for a moving root. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {s t : Addr H r} {W Z₀ : MatrixState H r}

def maskRows (d : ℕ) (W : MatrixState H r) : MatrixState H r :=
  fun s x => Live d s ∧ W s x

def Pass (d : ℕ) (A : Raw (Tests V)) (W : MatrixState H r) (t : Addr H r) :=
  ∀ s, Live d s → s ≤ t → ∀ x, W s x ↔ clause A (maskRows d W) s x

def Readable (H : HeadData V) (W : MatrixState H r) :=
  ∀ {X : Type} {Γ : Set (X → U)}, Knows H Γ (fun _ => W)

theorem Readable.knows (h : Readable H W) : Knows H Γ (fun _ => W) := @h X Γ

variable {z i b j x : X → U}

theorem quad_small (a : Term Γ z) (t : Term Γ i) (v : Term Γ b) (p : Term Γ j)
    (w : Term Γ x) : Def V Γ (fun y => Quad V (z y) (i y) (b y) (j y) (x y)) := by
  let e := Term.snd Γ (id : U → U)
  let l := Term.snd (up Γ id) (id : U → U)
  let r := Term.snd (up (up Γ id) id) (id : U → U)
  exact PacketTower.exists_mem a (PacketTower.exists_mem e (PacketTower.exists_mem (e.fst id)
    ((PacketTower.pair (((a.fst id).fst id).fst id) (l.fst id) r).and
    ((PacketTower.pair (l.fst id) (((t.fst id).fst id).fst id) (((v.fst id).fst id).fst id)).and
     (PacketTower.pair r (((p.fst id).fst id).fst id) (((w.fst id).fst id).fst id))))))

theorem record_small (d : ℕ) (A : Raw (Tests V)) {s : X → Addr H r} {y : X → Axis H}
    (a : Term Γ z) (t : Var H Γ s) (v : Point H Γ y) :
    Def V Γ (fun w => Record d A (z w) (s w) (y w)) := by
  refine t.split (P := fun w i => Quad V (z w) (num A i.val) (s w).target.val
    (if i.val < d then (s w).digits 0 else (s w).target).val (y w).val) ?_
  intro i
  have q : Point H Γ (fun w => if i.val < d then (s w).digits 0 else (s w).target) := by
    by_cases h : i.val < d
    · simp only [if_pos h]; exact t.digits _
    simp only [if_neg h]; exact t.target
  exact Eval.useAxis v (Eval.useAxis (t.target.fst Axis.val)
    (Eval.useAxis ((q.fst Axis.val).fst Axis.val)
      (quad_small (((a.fst Axis.val).fst Axis.val).fst Axis.val)
        (Term.const (num A i.val))
        ((Term.snd (up Γ Axis.val) Axis.val).fst Axis.val)
        (Term.snd _ Axis.val)
        (((Term.snd Γ Axis.val).fst Axis.val).fst Axis.val))))

theorem fetch_small (d : ℕ) (A : Raw (Tests V)) {g : X → U} (tg : Term Γ g) :
    Knows H Γ (fun w => fetch (r := r) d A (g w)) := by
  intro Y Δ π m s x t e
  have l := Map.fst Δ (id : U → U)
  exact PacketTower.exists_mem (m.term tg) (record_small d A (Term.snd _ _) (t.comp l) (l.point e))

theorem readable_read (d : ℕ) (A : Raw (Tests V)) (g : U) :
    Readable H (r := r) (fetch d A g) := by
  intro X Γ
  exact fetch_small d A (Term.const g)

theorem mask_knows {w : X → MatrixState H r} (d : ℕ) (h : Knows H Γ w) :
    Knows H Γ (fun x => maskRows d (w x)) := by
  intro Y Δ π m s x v u
  exact (live_small d v).and (h _ m v u)

theorem Pass.restrict (p : Pass d A W t) (l : s ≤ t) : Pass d A W s :=
  fun _ a h => p _ a (h.trans l)

theorem agree (p : ∀ t, Live d t → t < s → ∀ y, W t y ↔ Z₀ t y) :
    Agree (maskRows d W) (maskRows d Z₀) s := by
  intro t l y
  exact ⟨fun h => ⟨h.1,(p t h.1 l y).mp h.2⟩,fun h => ⟨h.1,(p t h.1 l y).mpr h.2⟩⟩

theorem coherent (w : Readable H W) (z : Readable H Z₀)
    (p : Pass d A W s) (q : Pass d A Z₀ t)
    {b : Addr H r} (gb : Live d b) (f : b ≤ s) (l : b ≤ t) (x : Axis H) :
    W b x ↔ Z₀ b x := by
  let P := fun b => Live d b → b ≤ s → b ≤ t → ∀ x, W b x ↔ Z₀ b x
  have h : RowRec.Small H P := by
    intro X Γ i v
    refine (live_small d v).imp ((v.le (Var.const s)).imp ((v.le (Var.const t)).imp (allAxis ?_)))
    intro Y Δ π m y a
    exact (w _ m (v.comp m) a).iff (z _ m (v.comp m) a)
  refine induction (P := P) h ?_ b gb f l x
  intro i ih gi fi li y
  have e : Agree (maskRows d W) (maskRows d Z₀) i :=
    agree fun j gj u => ih j u gj (u.le.trans fi) (u.le.trans li)
  exact (p _ gi fi y).trans (e.equiv.trans (q _ gi li y).symm)

theorem validate
    (past : ∀ t, Live d t → t < s → ∃ Y, Readable H Y ∧ Pass d A Y t ∧
      ∀ y, W t y ↔ Y t y)
    (step : ∀ t, Live d t → t ≤ s → ∀ x, Z₀ t x ↔ clause A (maskRows d W) t x) :
    Pass d A Z₀ s := by
  have early (b : Addr H r) (g : Live d b) (l : b < s) (x : Axis H) :
      Z₀ b x ↔ W b x := by
    obtain ⟨Y,h,p,f⟩ := past b g l
    have e : Agree (maskRows d W) (maskRows d Y) b := by
      apply agree
      intro i gi li y
      obtain ⟨L,u,q,v⟩ := past _ gi (li.trans l)
      exact (v y).trans (coherent u h q p gi le_rfl li.le y)
    exact (step b g l.le x).trans (e.equiv.trans ((p b g le_rfl x).symm.trans (f x).symm))
  intro b g h x
  have e : Agree (maskRows d W) (maskRows d Z₀) b :=
    agree fun j gj l y => (early j gj (l.trans_le h) y).symm
  exact (step b g h x).trans e.equiv

def pool (d : ℕ) (A : Raw (Tests V)) (u : U) : MatrixState H r :=
  fun s x => ∃ g, Mem V g u ∧ Pass d A (fetch d A g) s ∧ fetch d A g s x

theorem pool_eq {u g : U} (l : Mem V g u) (p : Pass d A (fetch d A g) s)
    (v : Live d s) (x : Axis H) : pool d A u s x ↔ fetch d A g s x := by
  constructor
  · rintro ⟨b,_,h,e⟩
    exact (coherent (readable_read d A b) (readable_read d A g) h p v le_rfl le_rfl x).mp e
  exact fun h => ⟨g,l,p,h⟩

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem pass_small {w : X → MatrixState H r} {t : X → Addr H r} (d : ℕ)
    (h : Knows H Γ w) (v : Var H Γ t) : Def V Γ (fun x => Pass d A (w x) (t x)) := by
  refine allIndex ?_
  intro Y Δ π m s l
  refine (live_small d l).imp ((l.le (v.comp m)).imp (allAxis ?_))
  intro Z Λ ρ n y k
  exact (h _ (m.trans n) (l.comp n) k).iff
    (clause_small P D (mask_knows d (h.comp (m.trans n))) (l.comp n) k)

theorem pool_knows {u : X → U} (d : ℕ) (t : Term Γ u) :
    Knows H Γ (fun w => pool d A (u w) (r := r)) := by
  intro Y Δ π m s x b e
  have l := Map.fst Δ (id : U → U)
  have a : Knows H (up Δ id) (fun w => fetch d A (r := r) w.2) :=
    fetch_small d A (Term.snd _ _)
  exact PacketTower.exists_mem (m.term t)
    ((pass_small P D d (w := fun w : Y × U => fetch d A w.2) @a (b.comp l)).and
      (a _ (Map.refl _) (b.comp l) (l.point e)))

theorem pool_readable (d : ℕ) (u : U) : Readable H (pool d A u (r := r)) := by
  intro X Γ
  exact pool_knows P D d (Term.const u)

#print axioms coherent
#print axioms validate
#print axioms pool_readable
end OmegaY.PTO.Gap.Thin.Bare.Endpoint
