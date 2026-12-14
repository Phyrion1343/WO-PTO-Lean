import OneYTruth.Gap.HullStages
import OneYTruth.Gap.BoundedCalc

/-!
# Bounding number-indexed searches by an old segment

All searches take place in the old interval above omega. A boundedly
defined enumeration for each nonempty segment suffices. Bounded
separation in the ambient structure forms the graph of the chosen
enumerations. Flattening that graph would violate the no-enumeration
sentence if the search results were cofinal in the head.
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

abbrev Cut (H : HeadData V) := Set.Ioo (γ H) (a H)
abbrev label (x : Cut H) := x.val.val

theorem cuts (H : HeadData V) :
    ∃ b, ∀ t, Mem V t b ↔ ∃ x : Cut H, label x = t := by
  let Y := Set.Iio (a H)
  let f : Y → U := fun x => x.val.val
  have term : Term {f} f := .inl rfl
  have p : Def V {f} (fun x => γ H < x.val) := Def.mem (Term.const H.omega) term
  obtain ⟨b,h,s⟩ := p.separate H H.height fun x => x.property
  refine ⟨b,fun t => ⟨fun l => ?_,?_⟩⟩
  · obtain ⟨z,hz,rfl⟩ := ((chart H).old _).mp (h _ l)
    exact ⟨⟨z,(s ⟨z,hz⟩).mp l,hz⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact (s ⟨z.val,z.property.2⟩).mpr z.property.1

theorem label_inj : Injective (label (H := H)) :=
  fun _ _ l => Subtype.ext (Axis.injective l)

theorem cut_lt {f g : X → Cut H} (l : Term Γ (fun x => label (f x)))
    (r : Term Γ (fun x => label (g x))) : Def V Γ (fun x => f x < g x) :=
  Def.mem l r

theorem cut_eq {f g : X → Cut H} (l : Term Γ (fun x => label (f x)))
    (r : Term Γ (fun x => label (g x))) : Def V Γ (fun x => f x = g x) :=
  (Def.eq l r).congr fun _ => label_inj.eq_iff

theorem cut_le {f g : X → Cut H} (l : Term Γ (fun x => label (f x)))
    (r : Term Γ (fun x => label (g x))) : Def V Γ (fun x => f x ≤ g x) :=
  (cut_lt r l).neg.congr fun _ => not_lt

theorem least_cut {P : Cut H → Prop} (p : Def V {label} P) (t : ∃ y, P y) :
    ∃ y, P y ∧ ∀ z, P z → y ≤ z := by
  obtain ⟨c,hc⟩ := cuts H
  obtain ⟨b,h,s⟩ := p.separate H c fun x => (hc _).mpr ⟨x,rfl⟩
  obtain ⟨x,l⟩ := t
  obtain ⟨u,m,min⟩ := regular H b ⟨_,(s x).mpr l⟩
  obtain ⟨y,rfl⟩ := (hc _).mp (h _ m)
  exact ⟨y,(s _).mp m,fun z e => le_of_not_gt fun lt => min _ lt ((s _).mpr e)⟩

abbrev Known (H : HeadData V) (Γ : Set (X → U)) (f : X → Cut H) :=
  BoundedDef.Eval V Γ label f

theorem select_cut (P : X → Cut H → Prop)
    (p : Def V (up Γ label) (fun z => P z.1 z.2)) (t : ∀ x, ∃ y, P x y) :
    ∃ f : X → Cut H, Known H Γ f ∧ ∀ x, P x (f x) := by
  have each (x) : Def V {label} (P x) := by
    apply p.comp (fun y => (x,y))
    rintro _ (rfl|⟨i,rfl⟩)
    · exact .inl rfl
    exact Term.const (i.val x)
  choose f good minimal using fun x => least_cut (each x) (t x)
  obtain ⟨c,hc⟩ := cuts H
  have a : Def V (up (up Γ label) label) (fun z : (X × Cut H) × Cut H => P z.1.1 z.2) := by
    apply p.comp (fun z : (X × Cut H) × Cut H => (z.1.1,z.2))
    rintro _ (rfl|⟨i,rfl⟩)
    · exact Term.snd _ _
    exact (((show Term Γ i.val from .inl i.property).fst label).fst label)
  have cmp : Def V (up (up Γ label) label)
      (fun z : (X × Cut H) × Cut H => z.1.2 ≤ z.2) :=
    cut_le ((Term.snd Γ label).fst label) (Term.snd _ label)
  refine ⟨f,(p.and ((a.imp cmp).all hc)).congr ?_,good⟩
  intro z
  exact ⟨fun ⟨l,m⟩ => le_antisymm (minimal _ _ l) (m _ (good _)),
    fun eq => ⟨eq ▸ good z.1, fun y h => eq.ge.trans (minimal _ _ h)⟩⟩

/-- A uniform definition of a head enumeration of each open segment.
The defining formula may have arbitrary fixed ambient parameters. -/
structure Listings (H : HeadData V) where
  pick : Cut H → Old V
  onto : ∀ y, Graph.Surj V (pick y).val H.omega (label y)
  rule : BoundedDef.Eval V {label} BoundedDef.old pick

theorem ordered {z x y : X → U} (s : Term Γ z) (l : Term Γ x) (r : Term Γ y) :
    Def V Γ (fun t => Graph.Pair V (z t) (x t) (y t)) := by
  refine ⟨Val.Bounded.ordered 8 9 10,Val.Bounded.ordered_small (.inr (by decide)),
    fun i => if i = 8 then z else if i = 9 then x else y,?_,fun t => ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  simp [EdgeCode.Sat,Val.Bounded.ordered_real (by unfold Delta.Clean; omega : Delta.Clean 8)
    (by unfold Delta.Clean; omega : Delta.Clean 9) (by unfold Delta.Clean; omega : Delta.Clean 10)]

theorem graphOf (H : HeadData V) (g : Num V → Old V)
    (d : BoundedDef.Eval V {nat} BoundedDef.old g) :
    ∃ G, ∀ (x : Num V) (y : Old V), Graph.Entry V G x.val y.val ↔ g x = y := by
  let Γ := ({BoundedDef.old} : Set (Old V → U))
  let Θ := up Γ (nat (V := V))
  have a : Term Γ BoundedDef.old := .inl rfl
  have b : Def V (up Θ BoundedDef.old) (fun z => g z.1.2 = z.2) := by
    apply Def.comp d (fun z : (Old V × Num V) × Old V => (z.1.2,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = nat := hj
    exact (Term.snd Γ nat).fst BoundedDef.old
  have pos : Def V (up Θ (BoundedDef.old (V:=V))) (fun z => Graph.Pair V z.1.1.val z.1.2.val z.2.val) :=
    ordered ((a.fst nat).fst BoundedDef.old) ((Term.snd Γ nat).fst BoundedDef.old) (Term.snd _ _)
  obtain ⟨G,_,spec⟩ := (((pos.and b).ex (olds H)).ex (BoundedDef.numbers H)).separate H H.carrier
    fun x => (H.old _).mp x.property
  refine ⟨G,fun x y => ?_⟩
  let u := OldInduction.old H x
  obtain ⟨z,p⟩ := Image.pair H.model u y
  have e : Graph.Pair V z.val x.val y.val := (Image.pair_part H z u y).mp p
  have iff : Graph.Entry V G x.val y.val ↔ Mem V z.val G := by
    rw [← pair_mem H,(HeadBackground.base H).pair_eq e]
  rw [iff,spec]
  constructor
  · rintro ⟨i,j,h,l⟩
    obtain ⟨p,q⟩ := h.injective e
    obtain rfl := Subtype.ext p
    obtain rfl := Subtype.ext q
    exact l
  · exact fun l => ⟨x,y,e,l⟩

theorem Listings.compose (L : Listings H) {f : X → Cut H} (w : Known H Γ f) :
    BoundedDef.Eval V Γ BoundedDef.old (fun x => L.pick (f x)) := by
  obtain ⟨c,hc⟩ := cuts H
  apply BoundedDef.Eval.bind (w.fst BoundedDef.old) hc
    (S := fun z => L.pick z.2 = z.1.2)
  apply Def.comp L.rule (fun z : (X × Old V) × Cut H => (z.2,z.1.2))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact (Term.snd Γ BoundedDef.old).fst label
  obtain rfl : j = label := hj
  exact Term.snd _ _

theorem Listings.listed (L : Listings H) {b : Num V → Cut H}
    (w : Known H {nat} b) :
    Nonempty (Listed H (fun i => (b i).val)) := by
  obtain ⟨G,spec⟩ := graphOf H _ (L.compose w)
  exact ⟨G,fun i => ⟨_,L.onto (b i),fun y => (spec i y).trans eq_comm⟩⟩

theorem boundOfListed (L : Listings H) (P : Projections V) (A : Raw (Tests V))
    (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    {b : Num V → Cut H} (w : Known H {nat} b) :
    ∃ z : Cut H, ∀ i, b i ≤ z := by
  obtain ⟨l⟩ := L.listed w
  obtain ⟨f,dom,small,hit⟩ := flatten l P A fun i => (b i).property.2
  by_contra unbounded
  apply no
  refine ⟨f,dom,fun y => ⟨?_,fun ⟨i,e⟩ => small i y e⟩⟩
  intro h
  obtain ⟨x,l,rfl⟩ := ((chart H).old y).mp h
  have w : ∃ i, x < (b i).val := by
    by_cases t : γ H < x
    · by_contra c
      exact unbounded ⟨⟨x,t,l⟩,fun i => (show (b i).val ≤ x from
        le_of_not_gt fun k => c ⟨i,k⟩)⟩
    exact ⟨A.zero,(le_of_not_gt t).trans_lt (b _).property.1⟩
  obtain ⟨i,p⟩ := (hit x).mpr w
  exact ⟨_,p⟩

structure Resources (H : HeadData V) (A : Raw (Tests V)) where
  lists : Listings H
  projections : Projections V
  no : ¬ ∃ f, Graph.Surj V f H.omega H.height

theorem Resources.bound (C : Resources H A)
    (Q : Num V → Cut H → Prop)
    (defn : Def V (up {nat} label) (fun z => Q z.1 z.2))
    (total : ∀ i, ∃ v, Q i v)
    (mono : ∀ i, Monotone (Q i)) :
    ∃ v, ∀ i, Q i v := by
  obtain ⟨b,w,l⟩ := select_cut Q defn total
  obtain ⟨v,hv⟩ := boundOfListed C.lists C.projections A C.no w
  exact ⟨v,fun i => mono i (hv i) (l i)⟩

#print axioms graphOf
#print axioms Resources.bound

end OmegaY.PTO.Gap.Thin.HullClosure
