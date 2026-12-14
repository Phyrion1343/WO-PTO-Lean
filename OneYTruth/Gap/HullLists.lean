import OneYTruth.Gap.HullIteration
import OneYTruth.Gap.BoundedFiber

/-!
# Quantifying over old enumerations of varying closed cuts

The test for an enumeration reads only numerical arguments and old
ordinal labels. There is no need to control other entries of a candidate.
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


structure Listing (u : Cut H) where
  graph : Old V
  iso : Num V ≃ Set.Iic u.val
  list : Lists H graph.val iso

def Reads (u : Cut H) (g : Old V) :=
  (∀ i : Num V, ∃ y : Axis H, y < a H ∧ Graph.Entry V g.val i.val y.val ∧ y ≤ u.val ∧
    ∀ z : Axis H, z < a H → Graph.Entry V g.val i.val z.val → y = z) ∧
  (∀ y : Axis H, y ≤ u.val → ∃ i : Num V, Graph.Entry V g.val i.val y.val ∧
    ∀ j : Num V, Graph.Entry V g.val j.val y.val → i = j)

theorem reads_iff {u : Cut H} {g : Old V} :
    Reads u g ↔ ∃ l : Listing u, l.graph = g := by
  constructor
  · rintro ⟨total,sur⟩
    choose f hi read le uniq using total
    let e : Num V → Set.Iic u.val := fun i => ⟨f i,le i⟩
    have hit (i : Num V) (z : Axis H) (l : z < a H) :
        Graph.Entry V g.val i.val z.val ↔ (e i).val = z :=
      ⟨uniq i z l,fun t => t ▸ (show Graph.Entry V g.val i.val (e i).val.val from read i)⟩
    have inj : Injective e := by
      intro i j h
      obtain ⟨x,_,w⟩ := sur _ (le j)
      exact (w i ((hit _ _ (hi j)).mpr (congrArg Subtype.val h))).symm.trans (w j (read j))
    have onto : Surjective e := by
      intro y
      obtain ⟨x,p,_⟩ := sur _ y.property
      exact ⟨x,Subtype.ext ((hit x _ (y.property.trans_lt u.property.2)).mp p)⟩
    exact ⟨⟨g,Equiv.ofBijective e ⟨inj,onto⟩,hit⟩,rfl⟩
  · rintro ⟨l,rfl⟩
    constructor
    · intro i
      have lt := (l.iso i).property.trans_lt u.property.2
      exact ⟨_,lt,(l.list _ _ lt).mpr rfl,(l.iso i).property,fun z t => (l.list _ z t).mp⟩
    intro y le
    obtain ⟨i,e⟩ := l.iso.surjective ⟨y,le⟩
    have hit (j) : Graph.Entry V l.graph.val (nat j) y.val ↔ l.iso j = ⟨y,le⟩ :=
      (l.list _ _ (le.trans_lt u.property.2)).trans ⟨fun p => Subtype.ext p,fun p => congrArg Subtype.val p⟩
    exact ⟨_,(hit _).mpr e,fun j p => l.iso.injective (e.trans ((hit j).mp p).symm)⟩

theorem reads_def {u : X → Cut H} {g : X → Old V}
    (l : Term Γ (fun x => label (u x))) (t : Term Γ (fun x => (g x).val)) :
    Def V Γ (fun x => Reads (u x) (g x)) := by
  obtain ⟨_,b⟩ := RowMatrix.digit_bound H
  let O := Axis.val (M := H)
  let N := nat (V := V)
  let d := axes H b
  let n := BoundedDef.numbers H
  apply Def.and
  · have ty := (Term.snd Γ N).fst O
    have ly := ((t.fst N).fst O)
    have yy := Term.snd (up Γ N) O
    have zy := Term.snd (up (up Γ N) O) O
    have entry := Def.entry (V := V) ly ty yy
    have zentry := Def.entry (V := V) (ly.fst O) (ty.fst O) zy
    have low : Def V (up (up Γ N) O) (fun z => z.2 ≤ (u z.1.1).val) :=
      (Def.mem ((l.fst N).fst O) yy).neg.congr fun _ => (not_lt : ¬ (_ : Axis H) < _ ↔ _ ≤ _)
    have eq : Def V (up (up (up Γ N) O) O) (fun z => z.1.2 = z.2) :=
      (Def.eq (yy.fst O) zy).congr fun _ => Axis.injective.eq_iff
    have last := ((Def.mem zy (Term.const H.height)).imp (zentry.imp eq)).all d
    exact (((Def.mem yy (Term.const H.height)).and
      (entry.and (low.and last))).ex d).all n
  have y := Term.snd Γ O
  have x := Term.snd (up Γ O) N
  have j := Term.snd (up (up Γ O) N) N
  have g := (t.fst O).fst N
  have low : Def V (up Γ O) (fun z => z.2 ≤ (u z.1).val) :=
    (Def.mem (l.fst O) y).neg.congr fun _ => (not_lt : ¬ (_ : Axis H) < _ ↔ _ ≤ _)
  have entry := Def.entry (V := V) g x (y.fst N)
  have jentry := Def.entry (V := V) (g.fst N) j ((y.fst N).fst N)
  have eq : Def V (up (up (up Γ O) N) N) (fun z => z.1.2 = z.2) :=
    (Def.eq (x.fst N) j).congr fun _ => Subtype.val_inj
  exact (low.imp ((entry.and ((jentry.imp eq).all n)).ex n)).all d

theorem some_list {u : X → Cut H} (l : Term Γ (fun x => label (u x)))
    {S : ∀ x, Listing (u x) → Prop}
    (defn : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ b : ∀ y, Listing (u (π y)), Term Δ (fun y => (b y).graph.val) →
      Def V Δ (fun y => S (π y) (b y))) :
    Def V Γ (fun x => ∃ b, S x b) := by
  have ok : Def V (up Γ (BoundedDef.old (V := V)))
      (fun z => ∃ b : Listing (u z.1), b.graph = z.2) :=
    (reads_def (u := u ∘ Prod.fst) (g := Prod.snd)
      (l.fst BoundedDef.old) (Term.snd _ _)).congr fun _ => reads_iff
  exact Def.exFiber (olds H) (fun x (b : Listing (u x)) => b.graph) ok defn

theorem has_listing (H : HeadData V) (hc : Graph.HC (part V)) (u : Cut H) :
    Nonempty (Listing u) := by
  obtain ⟨g,e,list⟩ := head_bijection H hc u.property.1 u.property.2
  exact ⟨g,e,list⟩

#print axioms some_list
#print axioms has_listing

end OmegaY.PTO.Gap.Thin.HullClosure
