import OneYTruth.Gap.AuxLaw
/-! Change of representatives for arbitrary formulas. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Lawful
variable {B : Frame K r m N R O} (h : Lawful B)

def env (v : Val N R O) : Val h.Num R h.Ord := ⟨h.num ∘ v.num,v.real,h.ord ∘ v.ord⟩

theorem legal (u : Keys K O) : h.norm.legal (h.ord ∘ u) ↔ B.legal u := by
  unfold Frame.legal
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    or_congr (h.ord_lt _ _) h.ord_eq

theorem earlier (u t : Keys K O) : h.norm.earlier (h.ord ∘ u) (h.ord ∘ t) ↔ B.earlier u t := by
  unfold Frame.earlier
  exact exists_congr fun _ =>
    and_congr (forall_congr' fun _ => forall_congr' fun _ => h.ord_eq) (h.ord_lt _ _)

theorem atom (a : Atom K r m) (v : Val N R O) :
    h.norm.atom (h.env v) a ↔ B.atom v a := by
  cases a with
  | bot => rfl
  | numEq => exact h.num_eq
  | test => exact (h.test _ _ _ _ _ (h.num_out _) (h.num_out _)).symm
  | mem => exact (h.mem _ _ _ (h.num_out _)).symm
  | same => exact h.ord_eq
  | below => exact h.ord_lt _ _
  | legal u => exact h.legal (v.ord ∘ u)
  | past u t => exact and_congr (h.legal (v.ord ∘ u)) (h.earlier (v.ord ∘ u) (v.ord ∘ t))
  | call j u a =>
    exact (h.call j (v.ord ∘ u) (fun i => (h.ord (v.ord (u i))).out) (v.arg a)
      ⟨fun i => (h.num (v.num (a.num i))).out,v.real ∘ a.real,
        fun i => (h.ord (v.ord (a.ord i))).out⟩ rfl
      (fun _ => h.ord_out _) (fun _ => h.num_out _) (fun _ => h.ord_out _)).symm

theorem holds (p : F K r m) (v : Val N R O) :
    h.norm.holds (h.env v) p ↔ B.holds v p := by
  induction p generalizing v with
  | atom a => exact h.atom a v
  | imp p q l r => exact imp_congr (l _) (r _)
  | all s i p ih =>
    cases s with
    | num =>
      have surj : Surjective h.num := Quotient.mk_surjective
      rw [Frame.holds,Frame.holds,surj.forall]
      exact forall_congr' fun x => by
        simpa only [env,comp_update] using ih {v with num := update v.num i x}
    | set =>
      exact forall_congr' fun x => ih {v with real := update v.real i x}
    | ord =>
      have surj : Surjective h.ord := Quotient.mk_surjective
      rw [Frame.holds,Frame.holds,surj.forall]
      exact forall_congr' fun x => by
        simpa only [env,comp_update] using ih {v with ord := update v.ord i x}

theorem valid (p : F K r m) : h.norm.valid p ↔ B.valid p := by
  refine ⟨fun t v => (h.holds p v).mp (t _),fun t v => ?_⟩
  let w : Val N R O := ⟨Quotient.out ∘ v.num,v.real,Quotient.out ∘ v.ord⟩
  have e : h.env w = v := by
    simp [env,w,num,ord,Function.comp_def,Quotient.out_eq]
  exact e ▸ (h.holds p w).mpr (t w)

end Lawful

def Satisfies (B : Frame K r m N R O) (T : Theory K r m) := ∀ p ∈ T, B.valid p

theorem Models.normalize {S : Signature K r m} {B : Named K r m} (s : Models B (theory S)) :
    Satisfies s.lawful.norm (theory S) :=
  fun p h => (s.lawful.valid p).mpr (s _ h)

#print axioms Lawful.holds
#print axioms Models.normalize
end OmegaY.PTO.Gap.Aux
