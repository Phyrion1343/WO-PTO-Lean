import OneYTruth.ACA.Diagram

/-! The diagram respects equality. The quotient satisfies every true
predicate-free sentence of the chosen number vocabulary. -/
namespace OneY.PairPTO.ACA.Generic
open Ordinal
variable {R : Rel} {V : Voc} {e : Ord} (g : Generic R e V)

private theorem combine {p q r : Fml} {ρ : Env} (u : p.Pure) (v : q.Pure) (w : r.Pure)
    (h : ∀ σ, p.Real V (fun _ => False) σ → q.Real V (fun _ => False) σ →
      r.Real V (fun _ => False) σ) (a : g.sat p ρ) (b : g.sat q ρ) : g.sat r ρ := by
  by_contra bad
  have f := g.transfer_pure (.neg (.and (.and p q) (.neg r))) ⟨⟨u,v⟩,w⟩
    (fun σ z => z.2 (h σ z.1.1 z.1.2)) ρ
  exact (g.sat_neg _ _).mp f ((g.sat_and _ _ _).mpr
    ⟨(g.sat_and _ _ _).mpr ⟨a,b⟩,(g.sat_neg _ _).mpr bad⟩)

theorem eqn_equiv : Equivalence g.eqn := by
  refine ⟨fun x => g.transfer_pure (.eq 0 0) trivial (fun _ => rfl) (fun _ => x),?_,?_⟩
  · intro x y t
    let ρ : Env := fun i => if i = 0 then x else y
    exact g.combine (p := .eq 0 1) (q := .eq 0 1) (r := .eq 1 0) (ρ := ρ)
      trivial trivial trivial (fun _ a _ => Eq.symm a) t t
  · intro x y z a b
    let ρ : Env := fun i => if i = 0 then x else if i = 1 then y else z
    exact g.combine (p := .eq 0 1) (q := .eq 1 2) (r := .eq 0 2) (ρ := ρ)
      trivial trivial trivial (fun _ l r => Eq.trans l r) a b

theorem atom_one (r : Nat) {x y z : Nat} (t : g.eqn x y) (a : g.atom r x z) :
    g.atom r y z := by
  let ρ : Env := fun i => if i = 0 then x else if i = 1 then y else z
  exact g.combine (p := .eq 0 1) (q := .rel r 0 2) (r := .rel r 1 2) (ρ := ρ)
    trivial trivial trivial (fun σ (l : σ 0 = σ 1) (u : V r (σ 0) (σ 2)) =>
      show V r (σ 1) (σ 2) from l ▸ u) t a

theorem atom_two (r : Nat) {x y z : Nat} (t : g.eqn x y) (a : g.atom r z x) :
    g.atom r z y := by
  let ρ : Env := fun i => if i = 0 then x else if i = 1 then y else z
  exact g.combine (p := .eq 0 1) (q := .rel r 2 0) (r := .rel r 2 1) (ρ := ρ)
    trivial trivial trivial (fun σ (l : σ 0 = σ 1) (u : V r (σ 2) (σ 0)) =>
      show V r (σ 2) (σ 1) from l ▸ u) t a

theorem mark_respects {x y : Nat} (l : g.eqn x y) (a : g.mark x) : g.mark y := by
  by_contra n
  obtain ⟨q,m,u,v⟩ := g.both l a
  obtain ⟨t,b,w⟩ := (g.opposite (.pred 0) (fun _ => y)).mpr n
  obtain ⟨p,_,s,i⟩ := g.dir q m t b
  refine p.bad ⟨_,finite_low e 0,fun σ => ?_⟩
  by_cases eq : σ x = σ y
  · have h : Form.lit true (σ y) ∈ Seq p.ctx σ := ⟨_,Cond.contains i w,rfl⟩
    rw [← eq] at h
    exact .ax h ⟨_,Cond.contains s v,rfl⟩
  · exact (Form.not_truth_der R eq).weaken (Set.singleton_subset_iff.mpr ⟨_,Cond.contains s u,rfl⟩)

def model : PreModel where
  E := g.eqn
  V := g.atom
  P := g.mark
  equiv := g.eqn_equiv
  rel r _ _ _ _ l h := ⟨fun a => g.atom_two r h (g.atom_one r l a),
    fun a => g.atom_two r (g.eqn_equiv.symm h) (g.atom_one r (g.eqn_equiv.symm l) a)⟩
  pred l := ⟨g.mark_respects l,g.mark_respects (g.eqn_equiv.symm l)⟩

theorem realizes (p : Fml) (ρ : Env) :
    p.Real g.model.relQ g.model.predQ (g.model.quo ∘ ρ) ↔ g.sat p ρ :=
  (g.model.transfer ρ p).trans (g.truth p ρ).symm

theorem arithmetic (p : Fml) (s : p.Pure) (h : ∀ ρ, p.Real V (fun _ => False) ρ)
    (τ : Nat → g.model.Dom) : p.Real g.model.relQ g.model.predQ τ := by
  obtain ⟨ρ,rfl⟩ := g.model.lift_assignment τ
  exact (g.realizes _ _).mpr (g.transfer_pure _ s h ρ)

end OneY.PairPTO.ACA.Generic

#print axioms OneY.PairPTO.ACA.Generic.arithmetic
