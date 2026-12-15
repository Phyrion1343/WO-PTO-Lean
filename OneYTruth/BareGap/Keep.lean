import OneYTruth.BareGap.Include

/-! Transport of arithmetic tests and arbitrary background ranks along the unchanged old carrier. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

open NatPlus (wObj)
variable (G : HeadData P) (C : Coding H P) (h : Induct C)
    {N : Type} {T : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def num : Num P ≃ Num (rel G C) :=
  Equiv.ofBijective (fun i => ⟨.inl i.val,(G.numbers i.val).mp i.property⟩) (by
    refine ⟨fun _ _ a => Subtype.ext (Sum.inl.inj (congrArg Subtype.val a)),?_⟩
    rintro ⟨z,m⟩
    obtain ⟨x,l,rfl⟩ := (pure _ _).mp m
    exact ⟨⟨_,(G.numbers _).mpr l⟩,rfl⟩)

theorem omega : copy G C (wObj G) = wObj (head G C h) := rfl
theorem num_spec (x : Num P) :
    copy G C (OldInduction.old G x) = OldInduction.old (head G C h) (num G C x) := rfl

theorem pair_old (x y z : Old P) :
    Graph.Pair (part P) z x y ↔ Graph.Pair (part (rel G C)) ((copy G C) z) ((copy G C) x) ((copy G C) y) := by
  let σ := fun i : ℕ => if i = 0 then z else if i = 1 then x else y
  have q := equivalent (Val.pair_matrix 0 1 2) (copy G C) (faithful G C) σ
  rw [EdgeCode.Sat,EdgeCode.Sat,Graph.pair_real,Graph.pair_real] at q
  exact q

theorem relation (t : ℕ) (x y : Num P) :
    Eliminate.relation G t x y ↔ Eliminate.relation (head G C h) t ((num G C) x) ((num G C) y) := by
  let σ := fun i : ℕ => if i = 0 then wObj G else if i = 1 then OldInduction.old G x else OldInduction.old G y
  have q := equivalent ((BareRun.formula t).small 0 1 2) (copy G C) (faithful G C) σ
  rw [EdgeCode.Sat,EdgeCode.Sat,(BareRun.formula t).read,(BareRun.formula t).read] at q
  simp only [σ,comp_apply,if_pos,show (1 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 0 by decide,show (2 : ℕ) ≠ 1 by decide,omega G C h] at q
  exact q

def placed (L : RankTransfer.Placement G T D) :
    RankTransfer.Placement (head G C h) T D where
  B := L.B
  e := L.e.trans (num G C)
  agree t x y := (relation G C h t (L.e x) (L.e y)).symm.trans (L.agree t x y)
  map := L.map ∘ (copy G C).symm
  mem x y := by simp only [comp_apply,L.mem,(faithful G C),(copy G C).apply_symm_apply]
  nums n := by
    simp only [comp_apply,Equiv.trans_apply,← num_spec G C h,(copy G C).symm_apply_apply,L.nums]
  pair x y z h := L.pair _ _ _ ((pair_old G C _ _ _).mpr (by
    simp only [(copy G C).apply_symm_apply]; exact h))
  down z y l := by
    obtain ⟨x,h⟩ := L.down z ((copy G C).symm y) l
    exact ⟨(copy G C) x,by simp [h]⟩
  source := L.source

#print axioms placed
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
