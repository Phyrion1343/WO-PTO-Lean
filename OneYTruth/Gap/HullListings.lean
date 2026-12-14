import OneYTruth.Gap.HullCoverage
import OneYTruth.Gap.HullSupply
import OneYTruth.Gap.SegmentBound

/-!
# Uniform listings and closed chains in the constructible head

Pick a surjection onto each nonempty cut by minimizing an ordinal
description. Only these old surjections need a uniform definition.
The finite-coordinate searches can use arbitrary old presentations.
-/
namespace OmegaY.PTO.Gap.Thin.HullCatalog
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Reduct Formula Function HeadClock HullTriangle BoundedDef HullClosure
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}

def target (y : Cut H) := TupleCode.att y.val y.property.2

def Can (y : Cut H) (g : Old V) := Graph.Surj (part V) g (NatPlus.wObj H) (target y)

theorem can_def {y : X → Cut H} {g : X → Old V}
    (l : Term Γ (fun x => label (y x))) (s : Term Γ (fun x => (g x).val)) :
    Def V Γ (fun x => Can (y x) (g x)) := by
  refine (on_def H (y := fun _ => NatPlus.wObj H) s (Term.const _)).and ?_
  refine allOld H ?_
  intro Y Δ π m z t
  refine (mem_old_def (y := target ∘ y ∘ π) t (m.term l)).iff ?_
  refine exOld H ?_
  intro Z Θ ρ n u v
  exact entry_old_def (H := H) ((m.trans n).term s) v (n.term t)

theorem lift_can {y : Cut H} {g : Old V} (p : Can y g) :
    Graph.Surj V g.val H.omega (label y) := by
  refine ⟨(Image.onDomain_part H g _).mp p.1,fun z => ⟨fun m => ?_,?_⟩⟩
  · let t : Old V := ⟨z,H.closed (target y).property m⟩
    obtain ⟨x,e⟩ := (p.2 t).mp m
    exact ⟨x.val,(Image.entry_part H g x t).mp e⟩
  rintro ⟨x,e⟩
  obtain ⟨a,b⟩ := Image.old_coords H g e
  exact (p.2 ⟨z,b⟩).mpr ⟨⟨x,a⟩,(Image.entry_part H g _ _).mpr e⟩

def Candidate (y : Cut H) (i : O H) := ∃ g, Can y g ∧ Value H i g

def Chosen (y : Cut H) (g : Old V) :=
  ∃ i, Can y g ∧ Value H i g ∧ ∀ j, j < i → ¬ Candidate y j

theorem candidate_def {y : X → Cut H} {i : X → O H}
    (l : Term Γ (fun x => label (y x))) (s : Term Γ (fun x => mark (i x))) :
    Def V Γ (fun x => Candidate (y x) (i x)) := by
  refine exOld H ?_
  intro Y Δ π m z t
  exact (can_def (y := y ∘ π) (m.term l) t).and
    (HullCatalog.value_def (i := i ∘ π) (m.term s) t)

theorem chosen_def {y : X → Cut H} {g : X → Old V}
    (l : Term Γ (fun x => label (y x))) (s : Term Γ (fun x => (g x).val)) :
    Def V Γ (fun x => Chosen (y x) (g x)) := by
  refine exOrd ?_
  intro Y Δ π m i t
  refine (can_def (y := y ∘ π) (m.term l) (m.term s)).and
    ((HullCatalog.value_def t (m.term s)).and ?_)
  refine allOrd ?_
  intro Z Θ ρ n j u
  exact (lt_mark (y := i ∘ ρ) u (n.term t)).imp
    (candidate_def (y := y ∘ π ∘ ρ) ((m.trans n).term l) u).neg

theorem chosen_unique {y : Cut H} {g h : Old V} (p : Chosen y g) (q : Chosen y h) :
    g = h := by
  obtain ⟨i,a,b,c⟩ := p
  obtain ⟨j,d,e,f⟩ := q
  rcases lt_trichotomy i j with z|rfl|z
  · exact (f _ z ⟨_,a,b⟩).elim
  · exact value_unique b e
  exact (c _ z ⟨_,d,e⟩).elim

theorem chosen_total (H : HeadData V) (hc : Graph.HC (part V))
    (vl : Constructible Truth.checks (part V)) (y : Cut H) : ∃ g, Chosen y g := by
  obtain ⟨g,p⟩ := hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl)
    (target y) ⟨NatPlus.wObj H,y.property.1⟩
  obtain ⟨i,v⟩ := all_covered H vl g
  have l : Term {mark} (mark (H := H)) := .inl rfl
  obtain ⟨j,⟨h,s,t⟩,min⟩ := least_ord (P := Candidate y)
    (candidate_def (y := fun _ => y) (i := id) (Term.const _) l) ⟨i,g,p,v⟩
  exact ⟨h,j,s,t,min⟩

theorem listings (H : HeadData V) (hc : Graph.HC (part V))
    (vl : Constructible Truth.checks (part V)) : Nonempty (HullClosure.Listings H) := by
  choose pick hp using chosen_total H hc vl
  refine ⟨pick,fun y => ?_,?_⟩
  · obtain ⟨_,s,_⟩ := hp y
    exact lift_can s
  have l : Term {label} (label (H := H)) := .inl rfl
  exact (chosen_def (y := Prod.fst) (g := Prod.snd)
    (l.fst BoundedDef.old) (Term.snd _ _)).congr fun x =>
      ⟨fun t => chosen_unique (hp _) t,fun e => e ▸ hp _⟩

#print axioms listings


variable {A : Raw (Tests V)} {i k r : ℕ}

theorem chains {T : Fin r → U} {R : InternalHull.Rel k r (Axis H)}
    (rep : RowMatrix.Represents H A T R) (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V)) (vl : Constructible Truth.checks (part V))
    (no : ¬ ∃ f, Graph.Surj V f H.omega H.height) :
    letI := numOrder H
    ∀ z, z < a H → Nonempty (Chain H (DiagramCode.Coded A) R z) := by
  obtain ⟨L⟩ := listings H hc vl
  exact HullClosure.chains rep F h law mix hc no L

theorem segments (M : Model true i V) (g : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A)
    {T : Fin (r+1) → U} {R : InternalHull.Rel k (r+1) (Axis M.toHeadData)}
    (rep : RowMatrix.Represents M.toHeadData A T R)
    (rows : letI := numOrder M.toHeadData
      InternalHull.Rows (DiagramCode.language M.toHeadData A k (r+1)) R (a M.toHeadData)) :
    Segments M.toHeadData A k r :=
  ⟨T,R,rep,rows,HullCatalog.chains rep g.frame h law mix M.hc M.vl M.no⟩

#print axioms chains
#print axioms segments


end OmegaY.PTO.Gap.Thin.HullCatalog
