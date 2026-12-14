import OneYTruth.Gap.HullBounds

/-!
# Recursion along the internal natural numbers

Only backwards-closed certificates are used. Every entry at a nonzero
index is justified by an entry for its immediate predecessor. A head
object need not represent an entire stage-by-stage computation. Both
totality and uniqueness follow by induction on a bounded predicate in
the ambient structure, so this works for nonstandard lengths.
-/
namespace OmegaY.PTO.Gap.Thin.HullClosure
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function InternalHull Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {k r : ℕ} {A : Raw (Tests V)} {u v : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic u} {R : InternalHull.Rel k r (Axis H)}

open BoundedDef
variable {X : Type} {Γ : Set (X → U)}


section
variable (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (s : Cut H) (f : Cut H → Cut H)

def Visit (t : Old V) (i : Num V) (y : Cut H) :=
  Graph.Entry V t.val i.val (label y)

def Trail (A : Raw (Tests V)) (t : Old V) :=
  ∀ i y, Visit t i y →
    (i = A.zero → y = s) ∧ (∀ j, A.S j = i → ∃ x, Visit t j x ∧ f x = y)

def Reached (A : Raw (Tests V)) (i : Num V) (y : Cut H) :=
  ∃ t, Trail s f A t ∧ Visit t i y

theorem visit_def {t : X → Old V} {i : X → Num V} {y : X → Cut H}
    (g : Term Γ (fun x => (t x).val)) (n : Term Γ (fun x => (i x).val))
    (l : Term Γ (fun x => label (y x))) :
    Def V Γ (fun x => Visit (t x) (i x) (y x)) :=
  Def.entry g n l

theorem seen_def (w : Known H {label} f) {t : X → Old V} {i : X → Num V} {y : X → Cut H}
    (g : Term Γ (fun x => (t x).val)) (n : Term Γ (fun x => (i x).val))
    (l : Term Γ (fun x => label (y x))) :
    Def V Γ (fun x => ∃ z, Visit (t x) (i x) z ∧ f z = y x) := by
  obtain ⟨_,c⟩ := cuts H
  have op : Def V (up Γ label) (fun z : X × Cut H => f z.2 = y z.1) := by
    apply Def.comp w (fun z : X × Cut H => (z.2,y z.1))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l.fst _
    obtain rfl : j = label := hj
    exact Term.snd _ _
  exact ((visit_def (t := t ∘ Prod.fst) (i := i ∘ Prod.fst) (y := Prod.snd)
    (g.fst label) (n.fst label) (Term.snd _ _)).and op).ex c

include F h in
theorem before_def (w : Known H {label} f) {t : X → Old V} {i : X → Num V} {y : X → Cut H}
    (g : Term Γ (fun x => (t x).val)) (n : Term Γ (fun x => (i x).val))
    (l : Term Γ (fun x => label (y x))) :
    Def V Γ (fun x => ∀ j, A.S j = i x → ∃ z, Visit (t x) j z ∧ f z = y x) := by
  obtain ⟨q,r⟩ := RowMatrix.succ_graph F h
  have eq : Def V (up Γ nat) (fun z : X × Num V => A.S z.2 = i z.1) :=
    (Def.entry (Term.const q.val) (Term.snd _ _) (n.fst _)).congr fun _ =>
      (r _ _).trans eq_comm
  exact (eq.imp (seen_def f w (t := t ∘ Prod.fst) (i := Prod.snd) (y := y ∘ Prod.fst)
    (g.fst _) (Term.snd _ _) (l.fst _))).all (BoundedDef.numbers H)

include F h in
theorem trail_def (w : Known H {label} f) {t : X → Old V}
    (g : Term Γ (fun x => (t x).val)) :
    Def V Γ (fun x => Trail s f A (t x)) := by
  obtain ⟨_,c⟩ := cuts H
  let Θ := up Γ (nat (V := V))
  let Δ := up Θ (label (H := H))
  let z : (X × Num V) × Cut H → Old V := fun x => t x.1.1
  let i : (X × Num V) × Cut H → Num V := fun x => x.1.2
  let y : (X × Num V) × Cut H → Cut H := Prod.snd
  have a : Term Δ (fun x => (z x).val) := (g.fst _).fst _
  have b : Term Δ (fun x => (i x).val) := (Term.snd _ _).fst _
  have d : Term Δ (fun x => label (y x)) := Term.snd _ _
  have zero : Def V Δ (fun x => i x = A.zero) :=
    (Def.eq b (Term.const A.zero.val)).congr fun _ => Subtype.val_inj
  have base : Def V Δ (fun x => y x = s) :=
    cut_eq (f := y) (g := fun _ => s) d (Term.const _)
  have cur := visit_def (t := z) (i := i) (y := y) a b d
  have prev := before_def F h f w (t := z) (i := i) (y := y) a b d
  exact ((cur.imp ((zero.imp base).and prev)).all c).all (BoundedDef.numbers H)

include F h in
theorem reached_def (w : Known H {label} f) {i : X → Num V} {y : X → Cut H}
    (n : Term Γ (fun x => (i x).val)) (l : Term Γ (fun x => label (y x))) :
    Def V Γ (fun x => Reached s f A (i x) (y x)) := by
  let g := Term.snd Γ (BoundedDef.old (V := V))
  have ok := trail_def F h s f w (t := Prod.snd) g
  have seen := visit_def (t := Prod.snd) (i := i ∘ Prod.fst) (y := y ∘ Prod.fst)
    g (n.fst _) (l.fst _)
  exact (ok.and seen).ex (olds H)

include F h in
theorem unique_def (w : Known H {label} f) :
    Reals V (fun i => ∃! y, Reached s f A i y) := by
  obtain ⟨_,c⟩ := cuts H
  let Γ := ({nat} : Set (Num V → U))
  let Θ := up Γ (label (H := H))
  have n : Term Γ nat := .inl rfl
  have a := reached_def F h s f w (i := Prod.fst) (y := Prod.snd)
    (n.fst label) (Term.snd Γ label)
  have b := reached_def F h s f w (i := fun z : (Num V × Cut H) × Cut H => z.1.1)
    (y := Prod.snd) ((n.fst label).fst label) (Term.snd Θ label)
  have eq : Def V (up Θ label) (fun z : (Num V × Cut H) × Cut H => z.2 = z.1.2) :=
    cut_eq (f := Prod.snd) (g := fun z => z.1.2) (Term.snd Θ label) ((Term.snd Γ label).fst label)
  exact ((a.and ((b.imp eq).all c)).ex c).reals H

include h in
theorem reached_zero : Reached s f A A.zero s := by
  letI := numOrder H
  obtain ⟨t,p⟩ := NatPlus.singleton H.model (OldInduction.old H A.zero)
    (TupleCode.att s.val s.property.2)
  have spec (i : Num V) (x : Cut H) : Visit t i x ↔ i = A.zero ∧ x = s := by
    rw [show Visit t i x ↔ Graph.Entry (part V) t (OldInduction.old H i)
        (TupleCode.att x.val x.property.2) from (Image.entry_part H t (OldInduction.old H i) (TupleCode.att x.val x.property.2)).symm,p]
    exact and_congr (OldInduction.old_inj H).eq_iff
      (Subtype.val_inj.symm.trans label_inj.eq_iff)
  refine ⟨t,fun i y v => ?_,(spec _ _).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨rfl,rfl⟩ := (spec _ _).mp v
  exact ⟨fun _ => rfl,fun j e => (h.ne_zero j e).elim⟩

include h in
theorem reached_succ {i : Num V} {x : Cut H} (r : Reached s f A i x) :
    Reached s f A (A.S i) (f x) := by
  letI := numOrder H
  obtain ⟨g,q,b⟩ := r
  obtain ⟨t,p⟩ := NatPlus.extend H.model g (OldInduction.old H (A.S i))
    (TupleCode.att (f x).val (f x).property.2)
  have spec (j : Num V) (y : Cut H) :
      Visit t j y ↔ Visit g j y ∨ j = A.S i ∧ y = f x := by
    have eq (z : Old V) : Visit z j y ↔ Graph.Entry (part V) z (OldInduction.old H j)
        (TupleCode.att y.val y.property.2) := (Image.entry_part H z (OldInduction.old H j) (TupleCode.att y.val y.property.2)).symm
    rw [eq,eq,p]
    exact or_congr Iff.rfl (and_congr (OldInduction.old_inj H).eq_iff
      (Subtype.val_inj.symm.trans label_inj.eq_iff))
  refine ⟨t,fun j y v => ?_,(spec _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (spec _ _).mp v with u|⟨rfl,rfl⟩
  · refine ⟨(q j y u).1,fun k a => ?_⟩
    obtain ⟨z,tz,w⟩ := (q j y u).2 _ a
    exact ⟨z,(spec _ _).mpr (.inl tz),w⟩
  · refine ⟨fun e => (h.ne_zero i e).elim,fun k e => ?_⟩
    obtain rfl := h.inj e
    exact ⟨x,(spec _ _).mpr (.inl b),rfl⟩

include F h in
theorem iterate (w : Known H {label} f) :
    ∃ b : Num V → Cut H, Known H {nat} b ∧ b A.zero = s ∧ ∀ i, b (A.S i) = f (b i) := by
  letI := numOrder H
  have main : ∀ i, ∃! y, Reached s f A i y := by
    apply F.induction _ (unique_def F h s f w)
    intro i ih
    rcases h.pred i with rfl|⟨j,rfl⟩
    · refine ⟨s,reached_zero h s f,?_⟩
      rintro y ⟨t,g,v⟩
      exact (g _ _ v).1 rfl
    obtain ⟨x,rx,only⟩ := ih j ((h.agree _ _).mpr (h.step j))
    refine ⟨f x,reached_succ h s f rx,?_⟩
    rintro y ⟨t,g,v⟩
    obtain ⟨z,u,rfl⟩ := (g _ _ v).2 j rfl
    exact congrArg f (only z ⟨t,g,u⟩)
  choose b rb using fun i => (main i).exists
  have d : Def V (up {nat} label) (fun p : Num V × Cut H => Reached s f A p.1 p.2) :=
    reached_def F h s f w (i := Prod.fst) (y := Prod.snd)
      ((show Term {nat} (nat (V := V)) from .inl rfl).fst label) (Term.snd _ _)
  refine ⟨b,d.congr (fun p => ⟨fun u => (main _).unique (rb _) u,
    fun e => e ▸ rb _⟩),(main _).unique (rb _) (reached_zero h s f),?_⟩
  exact fun i => (main _).unique (rb _) (reached_succ h s f (rb i))

end

theorem build (F : Frame V (fun _ => True)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (L : Listings H)
    (Q : Cut H → Cut H → Prop)
    (defn : Def V (up {label} label) (fun p => Q p.1 p.2))
    (total : ∀ u, ∃ v, Q u v)
    (sound : letI := numOrder H
             ∀ u v, Q u v → Step (DiagramCode.language H A k r) R (a H) u.val v.val)
    (z : Axis H) (lt : z < a H) :
    letI := numOrder H
    Nonempty (Chain H (DiagramCode.Coded A) R z) := by
  letI := numOrder H
  obtain ⟨x,l,t⟩ := (chart H).lim _ (max_lt (gamma_lt H) lt)
  obtain ⟨xl,zl⟩ := max_lt_iff.mp t
  let s : Cut H := ⟨x,xl,l⟩
  obtain ⟨f,w,good⟩ := select_cut Q defn total
  obtain ⟨b,db,start,next⟩ := iterate F h s f w
  obtain ⟨lst⟩ := L.listed db
  refine ⟨fun i => (b i).val,lst,fun i => (b i).property.2,⟨A.zero,?_⟩,?_⟩
  · rw [start]; exact zl
  · intro i
    refine ⟨A.S i,?_⟩
    rw [next]
    exact sound _ _ (good _)

#print axioms iterate
#print axioms build

end OmegaY.PTO.Gap.Thin.HullClosure
