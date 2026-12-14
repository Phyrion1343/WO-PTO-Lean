import OneYTruth.Gap.NameWide

/-! # Reserving one outer coordinate before a sum -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}


noncomputable def raise (H : HeadData V) (i : Index H k) : Index H k :=
  toLex (bump H (ofLex i).1,(ofLex i).2)

theorem raise_strict (H : HeadData V) : StrictMono (raise H (k := k)) := by
  letI := numOrder H
  intro i j p
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp p with t|⟨e,t⟩
  · exact .inl (bump_lt H t)
  exact .inr ⟨congrArg (bump H) e,t⟩

theorem raise_high (H : HeadData V) {i j : Index H k} (p : (ofLex i).1 = zNum H) :
    i < raise H j := by
  letI := numOrder H
  apply Prod.Lex.lt_iff.mpr
  left
  change (ofLex i).1 < bump H (ofLex j).1
  rw [p]
  exact (num_zero H _).trans_lt
    (show cast H (ofLex j).1 < cast H (bump H (ofLex j).1) from bump_gt H _)

theorem Input.raise_def {i j : X → Index H k} (p : Input H Γ i) (q : Input H Γ j) :
    Def V Γ (fun x => raise H (i x) = j x) := by
  letI := numOrder H
  have t := next_def (H := H) (x := fun x => cast H (ofLex (i x)).1)
    (y := fun x => cast H (ofLex (j x)).1) p.first q.first
  have d := Def.finite (V := V) H.carrier fun a => Def.eq (p.rest a) (q.rest a)
  refine (t.and d).congr ?_
  intro x
  rw [← bump_cast,(cast_strict H).injective.eq_iff]
  constructor
  · exact fun ⟨l,v⟩ => ofLex.injective (Prod.ext l
      (ofLex.injective (funext fun t => obj_inj H (Subtype.ext (v t)))))
  intro l
  change raise H (i x) = j x at l
  simp only [← l,raise,ofLex_toLex, and_self, forall_const]

end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {d b s : S.Obj} {l : Num V}

theorem large_sum (q : Query S C) (os : Head.Ord P s)
    (D : PacketTower.Below P s (M.idx (gate H k (bump H (zNum H)))))
    (o : Head.Ord P d) (h : PacketTower.Below P d (M.idx (gate H k l))) :
    ∃ b, Thin.Index.Plus P s d b ∧ PacketTower.Below P b (M.idx (gate H k (bump H l))) := by
  letI := numOrder H
  obtain ⟨x,_,e⟩ := PacketTower.zero M.head
  obtain ⟨y,r⟩ := PacketTower.one M.head
  have lt := PacketTower.zero_in_one M.head e r
  have ne : x ≠ y := fun d => irreflexive M.head _ (d ▸ lt)
  let R := fun i j (v : Index H k) => (i = x ∧ (ofLex v).1 = zNum H ∧ M.idx v = j) ∨
    (i = y ∧ ∃ u, M.idx u = j ∧ raise H u = v)
  refine M.place_op q (mul := false) ⟨R,bump H l,?_,?_,?_⟩ os o
  · rintro i j (⟨p,t⟩|⟨p,t⟩)
    · obtain ⟨a,t',rfl⟩ := (M.below _ _).mp (D _ t)
      have f := (before_gate H).mp t'
      rw [bump_cast,lt_next_iff] at f
      have g := (cast_strict H).injective (le_antisymm f (num_zero H _))
      exact ⟨a,f.trans_lt ((num_zero H l).trans_lt
        (show cast H l < cast H (bump H l) from bump_gt H _)),
        .inl ⟨PacketTower.zero_eq M.head p e,g,rfl⟩⟩
    obtain ⟨u,t',rfl⟩ := (M.below _ _).mp (h _ t)
    exact ⟨raise H u,bump_lt H ((before_gate H).mp t'),
      .inr ⟨PacketTower.one_eq M.head p r,u,rfl,rfl⟩⟩
  · rintro i j t r u v _ _ h (⟨rfl,l,rfl⟩|⟨rfl,a,rfl,rfl⟩) (⟨p,m,rfl⟩|⟨p,b,rfl,rfl⟩)
    · subst t
      exact (M.idx_mem _ _).mp (h.resolve_left (irreflexive M.head _)).2
    · exact raise_high H l
    · subst t
      rcases h with z|⟨z,_⟩
      · exact (e _ z).elim
      exact (ne z.symm).elim
    · subst t
      exact raise_strict H ((M.idx_mem _ _).mp (h.resolve_left (irreflexive M.head _)).2)
  intro X Γ i j v p r h
  refine Def.or ((p.eq (.const C x)).and
    (((Def.eq h.first (Term.const (zNum H).val)).congr fun _ => Subtype.ext_iff.symm).and
      ((M.ord_query q h).eq r))) ((p.eq (.const C y)).and ?_)
  refine some_index (H := H) (k := k) ?_
  intro Y Δ π incl u t
  exact ((M.ord_query q t).eq (r.comp π incl)).and (t.raise_def (h.comp π incl))

theorem height_block (D : M.FullDigits) :
    PacketTower.Below P M.head.height (M.idx (gate H k (bump H (zNum H)))) := by
  intro x p
  obtain ⟨u,rfl⟩ := (D x).mp p
  exact (M.idx_mem _ _).mpr ((before_gate H).mpr (bump_gt H (zNum H)))

theorem clock_bounds (q : Query S C) (D : M.FullDigits)
    (o : Head.Ord P d) (h : PacketTower.Below P d (M.idx (gate H k l))) :
    ∃ s b w, Thin.Index.Plus P M.head.height M.head.omega s ∧
      Thin.Index.Times P M.head.omega d b ∧ Thin.Index.Plus P s b w ∧
      PacketTower.Below P w (M.idx (gate H k (bump H (bump H l)))) := by
  letI := numOrder H
  have one := M.height_block D
  obtain ⟨s,sum,ps⟩ := M.large_sum q M.head.height_ord one (omega_ord M.head)
    (fun _ t => one _ (M.head.height_ord.1 _ (omega_below M.head) _ t))
  obtain ⟨b,op,pb⟩ := M.wide_product q o h
  let e := fun v : Index H k => raise H (raise H v)
  let R := fun i j (v : Index H k) =>
    (Thin.Index.Zero P i ∧ M.idx v = j ∧
      cast H (ofLex v).1 < cast H (twoN H)) ∨
    (Thin.Index.One P i ∧ ∃ u, M.idx u = j ∧ e u = v)
  suffices d : ∃ w, Thin.Index.Plus P s b w ∧
      PacketTower.Below P w (M.idx (gate H k (bump H (bump H l)))) by
    obtain ⟨w,v,h⟩ := d
    exact ⟨s,b,w,sum,op,v,h⟩
  refine M.place_op q (mul := false) ⟨R,bump H (bump H l),?_,?_,?_⟩ sum.2.2.1 op.2.2.1
  · rintro i j (⟨p,t⟩|⟨p,t⟩)
    · obtain ⟨a,t',rfl⟩ := (M.below _ _).mp (ps _ t)
      have f := (before_gate H).mp t'
      have g : cast H (twoN H) ≤ cast H (bump H (bump H l)) := by
        rcases (num_zero H l).lt_or_eq with t|t
        · exact (bump_lt H (bump_lt H t)).le
        obtain rfl := (cast_strict H).injective t
        exact le_rfl
      exact ⟨a,f.trans_le g,.inl ⟨p,rfl,f⟩⟩
    obtain ⟨u,t',rfl⟩ := (M.below _ _).mp (pb _ t)
    exact ⟨e u,bump_lt H (bump_lt H ((before_gate H).mp t')),.inr ⟨p,u,rfl,rfl⟩⟩
  · rintro i j t r u v _ _ h (⟨f,rfl,l⟩|⟨f,a,rfl,rfl⟩) (⟨p,rfl,m⟩|⟨p,b,rfl,rfl⟩)
    · exact (M.idx_mem _ _).mp (h.resolve_left (p _)).2
    · apply Prod.Lex.lt_iff.mpr
      left
      have g : cast H (twoN H) ≤ cast H (bump H (bump H (ofLex b).1)) := by
        rcases (num_zero H (ofLex b).1).lt_or_eq with t|t
        · exact (bump_lt H (bump_lt H t)).le
        rw [← (cast_strict H).injective t]
        exact le_rfl
      exact l.trans_le g
    · rcases h with z|⟨rfl,_⟩
      · exact (p _ z).elim
      exact (p _ (PacketTower.zero_in_one M.head p f)).elim
    · obtain rfl := PacketTower.one_eq M.head f p
      exact raise_strict H (raise_strict H ((M.idx_mem _ _).mp
        (h.resolve_left (irreflexive M.head _)).2))
  intro X Γ i j v p r h
  obtain ⟨z,_,z'⟩ := PacketTower.zero M.head
  obtain ⟨t,t'⟩ := PacketTower.one M.head
  have x := (p.eq (.const C z)).congr (Q := fun a => Thin.Index.Zero P (i a))
    (fun _ => ⟨fun m => m.symm ▸ z',fun m => PacketTower.zero_eq M.head m z'⟩)
  have y := (p.eq (.const C t)).congr (Q := fun a => Thin.Index.One P (i a))
    (fun _ => ⟨fun m => m.symm ▸ t',fun m => PacketTower.one_eq M.head m t'⟩)
  refine Def.or (x.and (((M.ord_query q h).eq r).and (Def.mem h.first (.const _)))) (y.and ?_)
  refine some_index (H := H) (k := k) ?_
  intro Y Δ π incl u a
  refine ((M.ord_query q a).eq (r.comp π incl)).and ?_
  have d : Def V Δ (fun z => ∃ w, raise H (u z) = w ∧ raise H w = v (π z)) := by
    refine some_index (H := H) (k := k) ?_
    intro W Θ μ incl' w g
    exact ((a.comp μ incl').raise_def g).and (g.raise_def ((h.comp π incl).comp μ incl'))
  exact d.congr fun _ => by simp [e]

#print axioms large_sum
#print axioms clock_bounds
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
