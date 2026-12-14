import OneYTruth.Gap.HullBounds
import OneYTruth.Gap.BoundedFiber
import OneYTruth.Gap.StripBound

/-!
# A definable injection of pairs of old ordinals into old ordinals

Collapse a lexicographic triangle in the head. Rectangles of variable
width do not nest as initial segments. Restricting each row to second
coordinates at most the first gives genuine initial segments. A final
bit records which of the original coordinates was larger.
-/
namespace OmegaY.PTO.Gap.Thin.HullTriangle
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock PairLex BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {s t : Old V} {x y u v : O H}

abbrev mark (i : O H) : U := i.val.val

theorem mark_inj : Injective (mark (H := H)) :=
  fun _ _ h => Subtype.ext (Axis.injective h)

theorem bounded (H : HeadData V) (t : U) : Mem V t H.height ↔ ∃ i : O H, mark i = t := by
  constructor
  · intro m
    obtain ⟨z,l,rfl⟩ := ((chart H).old _).mp m
    exact ⟨⟨z,l⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact z.property

def Triangle (H : HeadData V) (x y : O H) (s : Old V) :=
  ∀ z, Mem (part V) z s ↔ ∃ i j, Graph.Pair (part V) z (obj H i) (obj H j) ∧
    j ≤ i ∧ (i < x ∨ i = x ∧ j < y)

theorem triangle (H : HeadData V) (x y : O H) :
    ∃ s, Triangle H x y s := by
  obtain ⟨g,h⟩ := TestGraphs.product H.model (obj H (next H x)) (obj H (next H x))
  let p := Formula.ex 6 (.ex 7 (.and (Graph.pair 0 6 7)
    (.and (alt (bel 7 6) (.eq 7 6)) (alt (bel 6 8) (.and (.eq 6 8) (bel 7 9))))))
  have m : Matrix false p := .exists' _ rfl (.exists' _ rfl (.both
    (Pure.pair_matrix _ _ _) (.both (Val.alt_matrix (.mem _ _) (.eq _ _))
      (Val.alt_matrix (.mem _ _) (.both (.eq _ _) (.mem _ _))))))
  have fr : ¬p.free false 2 := by
    have a := Pure.pair_slots 0 6 7 2
    simp only [p,alt,free,bel,forall_const]
    grind
  let σ := update (update (fun _ : ℕ => g) 8 (obj H x)) 9 (obj H y)
  obtain ⟨s,w⟩ := H.model.separate _ m fr σ (fun _ _ => False)
  simp (disch := decide) only [p,σ,Real,Graph.pair_real,real_alt,update_self,update_of_ne,bel,
    ← show ∀ i j, Mem (part V) i j = part V 0 i j from fun _ _ => rfl] at w
  refine ⟨s,fun z => ?_⟩
  rw [w,h]
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,a',c',q,r,l⟩
    obtain ⟨rfl,rfl⟩ := q.injective e
    obtain ⟨i,_,rfl⟩ := (old_mem H _ _).mp b
    obtain ⟨j,_,rfl⟩ := (old_mem H _ _).mp d
    refine ⟨i,j,e,le_iff_lt_or_eq.mpr (r.imp (fun t => t) (fun t => obj_inj H t)),?_⟩
    exact l.imp (fun t => t) (fun b => ⟨obj_inj H b.1,b.2⟩)
  rintro ⟨i,j,e,k,l⟩
  have a := (lt_next_iff H i x).mpr (l.elim le_of_lt (fun t => t.1.le))
  exact ⟨⟨obj H i,a,obj H j,k.trans_lt a,e⟩,obj H i,obj H j,e,k.lt_or_eq.imp (fun t => t) (congrArg (obj H)),
    l.imp (fun t => t) (fun t => ⟨congrArg (obj H) t.1,t.2⟩)⟩

theorem Triangle.pairs (p : Triangle H x y s) : Pairs (part V) s := by
  intro z hz
  obtain ⟨i,j,q,_⟩ := (p z).mp hz
  exact ⟨_,_,q,ord H i,ord H j⟩

theorem Triangle.segment (p : Triangle H x y s) (q : Triangle H u v t)
    (h : y ≤ x) (l : x < u ∨ x = u ∧ y < v) : ∃ z, PairLex.Segment (part V) s t z := by
  obtain ⟨z,r⟩ := Image.pair H.model (obj H x) (obj H y)
  refine ⟨z,(q _).mpr ⟨_,_,r,h,l⟩,fun a => ?_⟩
  rw [p a,q a]
  constructor
  · rintro ⟨i,j,b,k,m⟩
    refine ⟨⟨i,j,b,k,?_⟩,(PairLex.lt b r).mpr ?_⟩
    · rcases m with m|⟨rfl,m⟩ <;> rcases l with l|⟨rfl,l⟩
      · exact .inl (m.trans l)
      · exact .inl m
      · exact .inl l
      · exact .inr ⟨rfl,m.trans l⟩
    · rw [PairLex.Before,← HeadClock.lt_iff,(obj_inj H).eq_iff,← HeadClock.lt_iff]
      exact m
  rintro ⟨⟨i,j,b,k,_⟩,m⟩
  rw [PairLex.lt b r,PairLex.Before,← HeadClock.lt_iff,(obj_inj H).eq_iff,← HeadClock.lt_iff] at m
  exact ⟨i,j,b,k,m⟩

def Measures (H : HeadData V) (x y z : O H) :=
  ∃ s, Triangle H x y s ∧ Size (part V) s (obj H z)

theorem measure (x y : O H) : ∃ z, Measures H x y z := by
  obtain ⟨s,h⟩ := triangle H x y
  obtain ⟨z,p⟩ := size H.model h.pairs
  exact ⟨asOrd H z (p.ord H.model h.pairs),s,h,p⟩

theorem measure_unique {x y u v : O H} (p : Measures H x y u) (q : Measures H x y v) :
    u = v := by
  obtain ⟨s,h,r,e,a⟩ := p
  obtain ⟨t,l,r',e',b⟩ := q
  obtain rfl := Image.ext H.model fun z => (h z).trans (l z).symm
  have ident : Initial (part V) s s := ⟨fun _ m => m,fun _ _ _ m _ => m⟩
  exact obj_inj H (Image.ext H.model fun z => (a z).trans ((exists_congr fun _ =>
    ⟨ident.transfer e e',ident.transfer e' e⟩).trans (b z).symm))

noncomputable def rank (x y : O H) := (measure x y).choose

theorem rank_lt (h : y ≤ x) (l : x < u ∨ x = u ∧ y < v) : rank x y < rank u v := by
  obtain ⟨s,p,m⟩ := (measure x y).choose_spec
  obtain ⟨t,q,n⟩ := (measure u v).choose_spec
  obtain ⟨z,r⟩ := p.segment q h l
  rw [HeadClock.lt_iff]
  exact r.less H.model q.pairs m n

theorem rank_injective (h : y ≤ x) (k : v ≤ u) (e : rank x y = rank u v) :
    x = u ∧ y = v := by
  have first : x = u := le_antisymm
    (le_of_not_gt fun l => (rank_lt (v := y) k (.inl l)).ne e.symm)
    (le_of_not_gt fun l => (rank_lt (v := v) h (.inl l)).ne e)
  subst u
  exact ⟨rfl,le_antisymm (le_of_not_gt fun l => (rank_lt k (.inr ⟨rfl,l⟩)).ne e.symm)
    (le_of_not_gt fun l => (rank_lt h (.inr ⟨rfl,l⟩)).ne e)⟩

theorem lt_mark {x y : X → O H} (l : Term Γ (fun z => mark (x z)))
    (r : Term Γ (fun z => mark (y z))) : Def V Γ (fun z => x z < y z) :=
  Def.mem l r

theorem eq_mark {x y : X → O H} (l : Term Γ (fun z => mark (x z)))
    (r : Term Γ (fun z => mark (y z))) : Def V Γ (fun z => x z = y z) :=
  (Def.eq l r).congr fun _ => mark_inj.eq_iff

theorem le_mark {x y : X → O H} (l : Term Γ (fun z => mark (x z)))
    (r : Term Γ (fun z => mark (y z))) : Def V Γ (fun z => x z ≤ y z) :=
  (lt_mark (x:=y) (y:=x) r l).neg.congr fun _ => not_lt

theorem exOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → O H, Term Δ (fun z => mark (y z)) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (BoundedDef.Map.fst Γ mark) Prod.snd (Term.snd _ _)).ex (bounded H)

theorem exOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → Old V, Term Δ (fun z => (y z).val) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (BoundedDef.Map.fst Γ BoundedDef.old) Prod.snd (Term.snd _ _)).ex (olds H)

theorem allOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → Old V, Term Δ (fun z => (y z).val) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (BoundedDef.Map.fst Γ BoundedDef.old) Prod.snd (Term.snd _ _)).all (olds H)

theorem allOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → O H, Term Δ (fun z => mark (y z)) → Def V Δ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (BoundedDef.Map.fst Γ mark) Prod.snd (Term.snd _ _)).all (bounded H)

include H in
theorem pair_old_def {x y z : X → Old V} (p : Term Γ (fun t => (z t).val))
    (l : Term Γ (fun t => (x t).val)) (r : Term Γ (fun t => (y t).val)) :
    Def V Γ (fun t => Graph.Pair (part V) (z t) (x t) (y t)) :=
  (HullClosure.ordered p l r).congr fun _ => (Image.pair_part H _ _ _).symm

include H in
theorem entry_old_def {x y z : X → Old V} (p : Term Γ (fun t => (z t).val))
    (l : Term Γ (fun t => (x t).val)) (r : Term Γ (fun t => (y t).val)) :
    Def V Γ (fun t => Graph.Entry (part V) (z t) (x t) (y t)) :=
  (Def.entry p l r).congr fun _ => (Image.entry_part H _ _ _).symm

theorem mem_old_def {x y : X → Old V}
    (l : Term Γ (fun t => (x t).val)) (r : Term Γ (fun t => (y t).val)) :
    Def V Γ (fun t => Mem (part V) (x t) (y t)) := Def.mem l r

theorem eq_old_def {x y : X → Old V}
    (l : Term Γ (fun t => (x t).val)) (r : Term Γ (fun t => (y t).val)) :
    Def V Γ (fun t => x t = y t) := (Def.eq l r).congr fun _ => Subtype.val_inj

theorem triangle_def {x y : X → O H} {s : X → Old V}
    (l : Term Γ (fun t => mark (x t))) (r : Term Γ (fun t => mark (y t)))
    (t : Term Γ (fun t => (s t).val)) :
    Def V Γ (fun t => Triangle H (x t) (y t) (s t)) := by
  refine allOld H ?_
  intro Z Θ π a z b
  refine (mem_old_def b (a.term t)).iff ?_
  refine exOrd ?_
  intro W Δ ρ c i d
  refine exOrd ?_
  intro M Λ τ g j e
  let k := c.trans g
  let w := a.trans k
  exact (pair_old_def (H := H) (x := obj H ∘ i ∘ τ) (y := obj H ∘ j)
    (k.term b) (g.term d) e).and ((le_mark e (g.term d)).and
      ((lt_mark (g.term d) (w.term l)).or
        ((eq_mark (g.term d) (w.term l)).and (lt_mark e (w.term r)))))

include H in
theorem edge_def {s r : X → Old V}
    (u : Term Γ (fun t => (s t).val)) (v : Term Γ (fun t => (r t).val)) :
    Def V Γ (fun t => Edges (part V) (s t) (r t)) := by
  refine allOld H ?_
  intro Y Δ π a x b
  refine allOld H ?_
  intro W Θ ρ c y d
  let k := a.trans c
  refine (entry_old_def (H := H) (k.term v) (c.term b) d).iff
    ((mem_old_def (c.term b) (k.term u)).and ((mem_old_def d (k.term u)).and ?_))
  let σ := fun i (z : W) => if i = 0 then x (ρ z) else y z
  have obs (i) : Term Θ (fun z => (σ i z).val) := by
    unfold σ; split_ifs
    · exact c.term b
    exact d
  exact (Def.head H (PairLex.order.small 0 0 1) σ obs).congr fun z =>
    PairLex.order.read _ _ _

include H in
theorem value_def {s r x y : X → Old V}
    (u : Term Γ (fun t => (s t).val)) (v : Term Γ (fun t => (r t).val))
    (l : Term Γ (fun t => (x t).val)) (d : Term Γ (fun t => (y t).val)) :
    Def V Γ (fun t => SetRank.Value (part V) (s t) (r t) (x t) (y t)) := by
  let σ := fun i (z : X) => if i = 6 then s z else if i = 7 then r z else
    if i = 0 then x z else y z
  have obs (i) : Term Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact u | exact v | exact l | exact d
  exact (Def.head H (SetRank.value_matrix 5) σ obs).congr fun z =>
    SetRank.value_real 5 (by decide)

include H in
theorem size_def {s b : X → Old V}
    (u : Term Γ (fun t => (s t).val)) (v : Term Γ (fun t => (b t).val)) :
    Def V Γ (fun t => Size (part V) (s t) (b t)) := by
  refine exOld H ?_
  intro Y Δ π a r d
  refine (edge_def (H := H) (a.term u) d).and ?_
  refine allOld H ?_
  intro W Θ ρ c z e
  refine (mem_old_def e ((a.trans c).term v)).iff ?_
  refine exOld H ?_
  intro M Λ τ f x t
  exact value_def (H := H) ((a.trans (c.trans f)).term u) ((c.trans f).term d) t (f.term e)

theorem rank_def {x y z : X → O H}
    (l : Term Γ (fun t => mark (x t))) (r : Term Γ (fun t => mark (y t)))
    (w : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => rank (x t) (y t) = z t) := by
  have p : Def V Γ (fun t => Measures H (x t) (y t) (z t)) := by
    refine exOld H ?_
    intro Y Δ π a s t
    exact (triangle_def (a.term l) (a.term r) t).and
      (size_def (H := H) (b := obj H ∘ z ∘ π) t (a.term w))
  exact p.congr fun t => ⟨measure_unique (measure _ _).choose_spec,
    fun h => h ▸ (show Measures H (x t) (y t) (rank (x t) (y t))
      from (measure _ _).choose_spec)⟩

theorem next_def {x y : X → O H}
    (l : Term Γ (fun t => mark (x t))) (r : Term Γ (fun t => mark (y t))) :
    Def V Γ (fun t => next H (x t) = y t) := by
  let σ := fun i (z : X) => if i = 0 then obj H (x z) else obj H (y z)
  have obs (i) : Term Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact l | exact r
  apply (Def.head H (Pure.succ_matrix 0 1) σ obs).congr
  intro t
  refine (Check.succ_real 0 1).trans ?_
  change Check.Succ (part V) (obj H (x t)) (obj H (y t)) ↔ _
  exact ⟨fun s => obj_inj H (Image.ext H.model fun z => (succ H (x t) z).trans (s z).symm),
    fun q => q ▸ (show Check.Succ (part V) (obj H (x t)) (obj H (next H (x t))) from
      succ H (x t))⟩

theorem least_ord {P : O H → Prop} (p : Def V {mark} P) (t : ∃ y, P y) :
    ∃ y, P y ∧ ∀ z, z < y → ¬P z := by
  obtain ⟨b,h,s⟩ := p.separate H H.height fun y => y.property
  obtain ⟨x,l⟩ := t
  obtain ⟨u,m,min⟩ := regular H b ⟨_,(s x).mpr l⟩
  obtain ⟨y,rfl⟩ := (bounded H _).mp (h _ m)
  exact ⟨y,(s _).mp m,fun z e t => min _ e ((s _).mpr t)⟩

theorem rank_grows (x y : O H) : x ≤ rank x y := by
  let P := fun i : O H => rank i (zero H) < i
  have d : Def V {mark} P := by
    have w : Def V {mark} (fun i : O H => ∃ z, rank i (zero H) = z ∧ z < i) := by
      refine exOrd ?_
      intro Y Δ π s z a
      have h := s.term (show Term {mark} (mark (H := H)) from .inl rfl)
      exact (rank_def (x := π) (y := fun _ => zero H) h (Term.const _) a).and
        (lt_mark (y := π) a h)
    exact w.congr fun _ => by simp [P]
  have lower (i) : i ≤ rank i (zero H) := by
    by_contra! bad
    obtain ⟨j,h,m⟩ := least_ord d ⟨i,bad⟩
    exact m _ h (rank_lt (h := zero_le H _) (.inl h))
  rcases (zero_le H y).lt_or_eq with lt|eq
  · exact (lower x).trans (rank_lt (zero_le H x) (.inr ⟨rfl,lt⟩)).le
  rw [← eq]; exact lower x

noncomputable def tag (x : O H) (p : O H) := rank (next H x) p

theorem tag_lo (x p : O H) : x < tag x p := (lt_next H _).trans_le (rank_grows _ _)

theorem tag_inj {p q : O H} (hp : p ≤ next H (zero H)) (hq : q ≤ next H (zero H))
    (e : tag x p = tag u q) : x = u ∧ p = q := by
  have l (x) : next H (zero H) ≤ next H x :=
    next_le H ((zero_le H x).trans_lt (lt_next H x))
  obtain ⟨a,t⟩ := rank_injective (hp.trans (l x)) (hq.trans (l u)) e
  exact ⟨le_antisymm ((lt_next_iff H _ _).mp ((lt_next H x).trans_eq a))
    ((lt_next_iff H _ _).mp ((lt_next H u).trans_eq a.symm)),t⟩

noncomputable def combine (x y : O H) :=
  if y ≤ x then tag (rank x y) (zero H)
  else tag (rank y x) (next H (zero H))

theorem combine_lo (x y : O H) : x < combine x y ∧ y < combine x y := by
  unfold combine
  split
  · rename_i k
    have h := (rank_grows x y).trans_lt (tag_lo _ (zero H))
    exact ⟨h,k.trans_lt h⟩
  · rename_i k
    have h := (rank_grows y x).trans_lt (tag_lo _ (next H (zero H)))
    exact ⟨(le_of_not_ge k).trans_lt h,h⟩

theorem combine_inj (e : combine x y = combine u v) : x = u ∧ y = v := by
  have k := lt_next H (zero H)
  unfold combine at e
  split_ifs at e with h l l
  · exact rank_injective h l (tag_inj k.le k.le e).1
  · exact (k.ne (tag_inj k.le le_rfl e).2).elim
  · exact (k.ne' (tag_inj le_rfl k.le e).2).elim
  · exact (rank_injective (le_of_not_ge h) (le_of_not_ge l) (tag_inj le_rfl le_rfl e).1).symm

theorem tag_rank_def (p : O H) {x y z : X → O H}
    (l : Term Γ (fun t => mark (x t))) (r : Term Γ (fun t => mark (y t)))
    (w : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => tag (rank (x t) (y t)) p = z t) := by
  have q : Def V Γ (fun t => ∃ i j, rank (x t) (y t) = i ∧ next H i = j ∧
      rank j p = z t) := by
    refine exOrd ?_
    intro Y Δ π s i a
    refine exOrd ?_
    intro Z Θ ρ m j b
    let k := s.trans m
    exact (rank_def (k.term l) (k.term r) (m.term a)).and
      ((next_def (m.term a) b).and (rank_def (y := fun _ => p) b (Term.const _) (k.term w)))
  exact q.congr fun _ => by simp [tag]

theorem combine_def {x y z : X → O H}
    (l : Term Γ (fun t => mark (x t))) (r : Term Γ (fun t => mark (y t)))
    (w : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => combine (x t) (y t) = z t) := by
  have p := le_mark r l
  apply ((p.and (tag_rank_def (zero H) l r w)).or
    (p.neg.and (tag_rank_def (next H (zero H)) r l w))).congr
  intro t
  unfold combine
  split <;> simp_all

#print axioms combine_lo
#print axioms combine_inj
#print axioms combine_def

end OmegaY.PTO.Gap.Thin.HullTriangle
