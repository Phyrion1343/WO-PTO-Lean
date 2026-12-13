import OneYTruth.OmegaPTO.Prefix
import OmegaY.Model
import Mathlib.Order.Shrink
import Mathlib.Data.Countable.Small

/-! Actual models of every arity and every finite number of bands.
Only a countable initial segment of the ordinal supply is used. -/
namespace OmegaY.PTO
open Keys
namespace Supply
open Model

variable {K n : Nat}

private theorem tabulate {A B : Type*} [Finite A] (p : A → Prop) (f : ∀ a, p a → B) :
    ∃ L : List B, ∀ b, b ∈ L ↔ ∃ a, ∃ h : p a, f a h = b := by
  classical
  letI := Fintype.ofFinite (Subtype p)
  refine ⟨Finset.univ.toList.map (fun a : Subtype p => f a.val a.property),fun b => ?_⟩
  simp

theorem complete (f : Fin n → Label) (s : StrictMono f) (c : Fin n)
    {u : Label} (b : ∀ a, f a < u) {q : Model.Key K} (ctrl : R K q (f c) u) :
    ∃ g : Fin n → Label, StrictMono g ∧ (∀ a, g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ (t : Template K n) a z, R K (eval t f) (f a) (f z) → R K (eval t g) (g a) (g z)) ∧
      (∀ (t : Template K n) a, eval t f < q → R K (eval t f) (f a) u →
        R K (eval t g) (g a) (f c)) := by
  obtain ⟨G,ge⟩ := tabulate (fun a : Template K n × Fin n × Fin n =>
    R K (eval a.1 f) (f a.2.1) (f a.2.2)) (fun a e =>
      (⟨a.1,a.2.1,a.2.2,s.lt_iff_lt.mp (Reflection.lower_lt _ e)⟩ : InternalAtom K n))
  obtain ⟨N,ne⟩ := tabulate (fun a : Template K n × Fin n =>
    eval a.1 f < q ∧ R K (eval a.1 f) (f a.2) u) (fun a _ =>
      (⟨a.1,a.2⟩ : TopAtom K n))
  have ig : Reflection.InternalHolds (keySyntax K) (R K) G f := by
    intro a h
    obtain ⟨x,p,rfl⟩ := (ge a).mp h
    exact p
  have nk : Reflection.KeysBelow (keySyntax K) N f q := by
    intro a h
    obtain ⟨x,p,rfl⟩ := (ne a).mp h
    exact p.1
  have ih : Reflection.TopHolds (keySyntax K) (R K) N f u := by
    intro a h
    obtain ⟨x,p,rfl⟩ := (ne a).mp h
    exact p.2
  obtain ⟨g,gs,gb,fix,_,inn,out⟩ := finite_reflection G N f c s b ig nk ih ctrl
  refine ⟨g,gs,gb,fix,?_,?_⟩
  · intro t a z p
    exact inn ⟨t,a,z,s.lt_iff_lt.mp (Reflection.lower_lt _ p)⟩
      ((ge _).mpr ⟨(t,a,z),p,rfl⟩)
  · intro t a l p
    exact out ⟨t,a⟩ ((ne _).mpr ⟨(t,a),⟨l,p⟩,rfl⟩)

structure Copy (Y : Type) [LinearOrder Y] where
  e : Y → Label
  s : StrictMono e
  p : Y
  E : Y
  bound : ∀ x, e x ≤ e E
  fill : ∀ z, z < e E → ∃ x, e x = z

def Copy.witness {Y : Type} [LinearOrder Y] (d : Copy Y)
    (init : R K (high K Label) (d.e d.p) (d.e d.E)) : Bands K 1 Y where
  R j q x y := j = 0 ∧ Fits q x ∧ R K (mapKey d.e q) (d.e x) (d.e y)
  p := d.p
  E := d.E
  lt := d.s.lt_iff_lt.mp (Reflection.lower_lt _ init)
  valid := fun {_ _ _ _} ⟨l,f,h⟩ => ⟨by omega,f,d.s.lt_iff_lt.mp (Reflection.lower_lt _ h)⟩
  initial := fun i l => ⟨by omega,high_fits _,init⟩
  weaken := fun {_ _ _ _ _} ⟨l,_,h⟩ f t =>
    ⟨l,f,key_weaken ((mapKey_strict d.s).monotone t) h⟩
  reflect := by
    rintro n f c i q u fs b ⟨rfl,_,ctrl⟩
    obtain ⟨g,s,gb,fix,inn,ends⟩ := complete (d.e ∘ f) (d.s.comp fs) c
      (fun a => d.s (b a)) ctrl
    choose v hv using fun a => d.fill (g a) ((gb a).trans_le (d.bound (f c)))
    have m : StrictMono v := fun {a z} t => d.s.lt_iff_lt.mp (by rw [hv,hv]; exact s t)
    have eq : d.e ∘ v = g := funext hv
    refine ⟨v,m,fun a => d.s.lt_iff_lt.mp (by rw [hv]; exact gb a),
      fun a l => d.s.injective ((hv a).trans (fix a l)),?_,?_⟩
    · rintro j t a z ⟨rfl,p,h⟩
      refine ⟨rfl,fits_move fs m p,?_⟩
      rw [map_eval,eq,hv,hv]
      rw [map_eval] at h
      exact inn _ _ _ h
    · rintro j t a l ⟨rfl,p,h⟩
      refine ⟨rfl,fits_move fs m p,?_⟩
      rw [map_eval,eq,hv]
      rw [map_eval] at h
      have lt := (l.resolve_left (lt_irrefl _)).2
      have le := mapKey_strict d.s lt
      rw [map_eval] at le
      exact ends _ _ le h

theorem one (K : Nat) : HasBands K 1 := by
  let a : TopAtom K 1 := ⟨fun _ => none,0⟩
  obtain ⟨u,lt,f,_,b,_,h⟩ := initial_finite_graph [] [a]
  let S := Set.Iic u
  have small : S.Countable := by
    have c : (Set.Iio u).Countable := Reflection.OrdinalSupply.countable_iio lt
    exact (c.insert u).mono fun x hx => (lt_or_eq_of_le hx).elim
      (fun l => Or.inr l) (fun e => Or.inl e)
  letI : Countable S := small
  let Y := Shrink.{0} S
  let iso : S ≃o Y := orderIsoShrink.{0} S
  let d : Copy Y := {
    e := fun x => (iso.symm x).val
    s := fun _ _ e => iso.symm.strictMono e
    p := iso ⟨f 0,(b 0).le⟩
    E := iso ⟨u,show u ≤ u from le_rfl⟩
    bound := fun x => by rw [OrderIso.symm_apply_apply]; exact (iso.symm x).property
    fill := fun z l => by
      rw [OrderIso.symm_apply_apply] at l
      exact ⟨iso ⟨z,l.le⟩,by rw [OrderIso.symm_apply_apply]⟩ }
  refine ⟨Y,inferInstance,iso.symm.injective.countable,inferInstance,⟨d.witness (K:=K) ?_⟩⟩
  simp only [d,OrderIso.symm_apply_apply]
  exact h a (by simp)

end Supply

theorem finite_band_truth (K r : Nat) : HasBands K r := prefix_jump (Supply.one (K+1)) r

end OmegaY.PTO
#print axioms OmegaY.PTO.finite_band_truth