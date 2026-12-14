import OneYTruth.Gap.EarlyTags
import OneYTruth.Gap.RankTransfer

/-! Arithmetic and rank transfer through a copy of the old carrier.
All tests are the original pure formulas on the old model. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function
open BoundedDef (Term)
open OldInduction (old)
open NatPlus (wObj)
attribute [local instance] indexOrder
variable {U X W' N : Type} {V : ℕ → U → U → Prop} {P : ℕ → X → X → Prop}
  {H : HeadData V} {G : HeadData P} {C : Coding H P} {k : ℕ}
  {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

namespace Copy
variable (F : Copy C G)

theorem omega : F.e (wObj H) = wObj G := by
  have ind (x : Old V) :
      Head.Inductive (part V) x ↔ Head.Inductive (part P) (F.e x) :=
    (Head.inductive_real 0 (by decide) (by decide)).symm.trans
      ((equivalent (Parse.inductive_matrix 0) F.e F.mem (fun _ => x)).trans
        (Head.inductive_real 0 (by decide) (by decide)))
  obtain ⟨a,e⟩ := F.e.surjective (wObj G)
  have l : Head.Inductive (part P) (F.e a) := e.symm ▸ G.omega_head.1
  apply Image.ext G.model
  intro y
  constructor
  · intro m
    obtain ⟨x,rfl⟩ := F.e.surjective y
    rw [← e,← F.mem]
    exact H.omega_head.2 _ ((ind a).mpr l) _ ((F.mem _ _).mpr m)
  exact G.omega_head.2 _ ((ind _).mp H.omega_head.1) _

noncomputable def num : Num V ≃ Num P :=
  let f : Num V → Num P := fun i =>
    ⟨(F.e (OldInduction.old H i)).val,(G.numbers _).mpr
      (show Mem (part P) (F.e (OldInduction.old H i)) (wObj G) from by
        rw [← F.omega,← F.mem]; exact NatPlus.mem H i)⟩
  Equiv.ofBijective f (by
    refine ⟨fun x y e => OldInduction.old_inj H
      (F.e.injective (Subtype.ext (congrArg (fun n : Num P => n.val) e))),?_⟩
    intro y
    obtain ⟨x,e⟩ := F.e.surjective (OldInduction.old G y)
    have m : Mem (part V) x (wObj H) := by
      rw [F.mem,e,F.omega]; exact NatPlus.mem G y
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x m
    exact ⟨i,Subtype.ext (congrArg (fun x : Old P => x.val) e)⟩)

theorem num_spec (x : Num V) : F.e (OldInduction.old H x) = OldInduction.old G (F.num x) := rfl

theorem num_read {Γ : Set (W' → U)} {i : W' → Num V}
    (a : Term Γ (fun x => (i x).val)) :
    C.Computed Γ (fun x => (F.num (i x)).val) :=
  F.read (fun x => OldInduction.old H (i x)) a

theorem pair (x y z : Old V) :
    Graph.Pair (part V) z x y ↔ Graph.Pair (part P) (F.e z) (F.e x) (F.e y) := by
  let σ := fun i : ℕ => if i = 0 then z else if i = 1 then x else y
  have q := equivalent (Val.pair_matrix 0 1 2) F.e F.mem σ
  rw [EdgeCode.Sat,EdgeCode.Sat,Graph.pair_real,Graph.pair_real] at q
  exact q

theorem relation (t : ℕ) (x y : Num V) :
    Eliminate.relation H t x y ↔ Eliminate.relation G t (F.num x) (F.num y) := by
  let σ := fun i : ℕ => if i = 0 then wObj H else if i = 1 then OldInduction.old H x else OldInduction.old H y
  have q := equivalent ((BareRun.formula t).small 0 1 2) F.e F.mem σ
  rw [EdgeCode.Sat,EdgeCode.Sat,(BareRun.formula t).read,(BareRun.formula t).read] at q
  simp only [σ,comp_apply,if_pos,show (1 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 0 by decide,show (2 : ℕ) ≠ 1 by decide,F.omega] at q
  exact q

noncomputable def placed (L : RankTransfer.Placement H W D) :
    RankTransfer.Placement G W D where
  B := L.B
  e := L.e.trans F.num
  agree t x y := (F.relation t (L.e x) (L.e y)).symm.trans (L.agree t x y)
  map := L.map ∘ F.e.symm
  mem x y := by simp only [comp_apply,L.mem,F.mem,F.e.apply_symm_apply]
  nums n := by
    simp only [comp_apply,Equiv.trans_apply,← F.num_spec,F.e.symm_apply_apply,L.nums]
  pair x y z h := L.pair _ _ _ ((F.pair _ _ _).mpr (by
    simp only [F.e.apply_symm_apply]; exact h))
  down z y l := by
    obtain ⟨x,h⟩ := L.down z (F.e.symm y) l
    exact ⟨F.e x,by simp [h]⟩
  source := L.source

theorem row {a d t : Old V} (h : Truth.RowTest (part V) a d t) :
    Truth.RowTest P (F.e a).val (F.e d).val (F.e t).val := by
  let σ := fun i : ℕ => if i = 4 then a else if i = 5 then d else t
  have b := equivalent Truth.checks.rowPure F.e F.mem σ
  apply ((oldWindow G).row_absolute G _ _ _).mp
  exact (Truth.checked _).row.mp (b.mp ((Truth.checked _).row.mpr h))

theorem defines {a b d t : Old V} (h : Levels.Def (part V) (Truth.tests (part V)) a b d t) :
    Levels.Def P (Truth.tests P) (F.e a).val (F.e b).val (F.e d).val (F.e t).val := by
  let σ := fun i : ℕ => if i = 4 then a else if i = 8 then b else if i = 9 then d else t
  let C := Truth.checks
  have u : Matrix false (Levels.defines C) :=
    Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.both (.mem _ _) (.exists' _ rfl
      (.both (.mem _ _) (.both C.changePure (Pure.entry_matrix _ _ _))))))
  have l : Matrix false (Levels.legal C) := .both (.mem _ _) C.paramsPure
  have m : Matrix false (Levels.definability C) :=
    .both (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.exists' _ rfl (.exists' _ rfl
      (.both l u))))) (Val.all_matrix _ (Val.all_matrix _
        (Val.imp_matrix l (.exists' _ rfl (.both (.mem _ _) u)))))
  have v := equivalent m F.e F.mem σ
  apply ((oldWindow G).def_absolute G _ _ _ _).mp
  exact (Truth.checked _).def_real.mp (v.mp ((Truth.checked _).def_real.mpr h))

#print axioms row
#print axioms defines
#print axioms omega
#print axioms placed
end Copy
end OmegaY.PTO.Gap.Thin.HeadClock
