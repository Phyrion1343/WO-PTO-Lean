import OneYTruth.OmegaPTO.FairStage
import OneYTruth.ACA

/-!
# Primitive recursion on a fixed arity of ordered keys

The alphabet is the actual option type underlying WithTop. A comparison
uses a constant number of primitive recursive tests even at arity zero.
-/
namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO

scoped instance top : Primcodable (WithTop Nat) :=
  inferInstanceAs (Primcodable (Option Nat))
scoped instance key (K : Nat) : Primcodable (Key K Nat) :=
  inferInstanceAs (Primcodable (Fin K → Option Nat))

variable {K : Nat} {A : Type} [Primcodable A]

theorem all_fin {p : Fin K → A → Prop} (h : ∀ i, PrimrecPred (p i)) :
    PrimrecPred (fun z => ∀ i, p i z) := by
  have aux (l : List (Fin K)) : PrimrecPred (fun z => ∀ i ∈ l, p i z) := by
    induction l with
    | nil =>
      exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (fun _ => by simp)
    | cons i l ih => exact ((h i).and ih).of_eq (fun _ => by simp)
  obtain ⟨l,_,hl⟩ := Finite.exists_univ_list (Fin K)
  exact (aux l).of_eq (fun _ => by simp [hl])

theorem ex_fin {p : Fin K → A → Prop} (h : ∀ i, PrimrecPred (p i)) :
    PrimrecPred (fun z => ∃ i, p i z) :=
  (all_fin (p:=fun i z => ¬ p i z) (fun i => (h i).not)).not.of_eq (fun _ => by simp)

theorem guard (b : Prop) {p : A → Prop} (h : PrimrecPred p) :
    PrimrecPred (fun z => b → p z) := by
  by_cases e : b
  · exact h.of_eq (fun _ => by simp [e])
  · exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq (fun _ => by simp [e])

theorem get (i : Fin K) : Primrec (fun q : Key K Nat => q i) := by
  change Primrec (fun q : Fin K → Option Nat => q i)
  exact Primrec.fin_app.comp Primrec.id (Primrec.const i)

theorem make {f : A → Key K Nat} (h : ∀ i, Primrec (fun z => f z i)) : Primrec f := by
  change Primrec (fun z (i : Fin K) => (f z i : Option Nat))
  apply Primrec.fin_curry.mpr
  exact ((Primrec.fin_curry₁ (f:=fun i z => (f z i : Option Nat))).mpr h).swap

theorem primrec_map {f : A → Nat → Nat} {t : A → Key K Nat} (hf : Primrec₂ f)
    (ht : Primrec t) : Primrec fun z => mapKey (f z) (t z) := by
  apply make
  intro i
  have p : Primrec (fun z => (t z i : Option Nat)) := (get i).comp ht
  exact Primrec.option_map p hf

theorem primrec_coord : Primrec coord := by
  change Primrec (fun n => (coord n : Option Nat))
  exact (Primrec.nat_casesOn₁ none (Primrec.option_some (α:=Nat))).of_eq
    (fun n => by cases n <;> rfl)

theorem primrec_unpack (K) : Primrec (unpack K) := by
  apply make
  intro i
  exact primrec_coord.comp (entry_pr.comp Primrec.id (Primrec.const i.val))

def read (w : WithTop Nat) : Nat := (w : Option Nat).getD 0

theorem read_pr : Primrec read :=
  Primrec.option_getD.comp (Primrec.id : Primrec (@id (Option Nat))) (Primrec.const 0)

theorem top_lt : PrimrecRel ((· < ·) : WithTop Nat → WithTop Nat → Prop) := by
  have a : PrimrecPred (fun z : WithTop Nat × WithTop Nat => z.1 = ⊤) :=
    Primrec.eq.comp Primrec.fst (Primrec.const _)
  have b : PrimrecPred (fun z : WithTop Nat × WithTop Nat => z.2 = ⊤) :=
    Primrec.eq.comp Primrec.snd (Primrec.const _)
  apply (a.not.and (b.or (Primrec.nat_lt.comp (read_pr.comp Primrec.fst)
    (read_pr.comp Primrec.snd)))).of_eq
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [read]
  rfl

theorem top_le : PrimrecRel ((· ≤ ·) : WithTop Nat → WithTop Nat → Prop) :=
  (top_lt.comp Primrec.snd Primrec.fst).not.of_eq (fun _ => not_lt)

theorem primrec_lt (K) : PrimrecRel ((· < ·) : Key K Nat → Key K Nat → Prop) := by
  change PrimrecPred (fun z : Key K Nat × Key K Nat =>
    ∃ i : Fin K, (∀ j, j < i → z.1 j = z.2 j) ∧ z.1 i < z.2 i)
  apply ex_fin
  intro i
  refine PrimrecPred.and ?_ (top_lt.comp ((get i).comp Primrec.fst) ((get i).comp Primrec.snd))
  apply all_fin
  intro j
  exact guard _ (Primrec.eq.comp ((get j).comp Primrec.fst) ((get j).comp Primrec.snd))

theorem primrec_le (K) : PrimrecRel ((· ≤ ·) : Key K Nat → Key K Nat → Prop) :=
  ((primrec_lt K).comp Primrec.snd Primrec.fst).not.of_eq (fun _ => not_lt)

theorem primrec_support (K) :
    PrimrecRel (fun (q : Key K Nat) (n : Nat) => ∀ i (x : Nat), q i = ↑x → x < n) := by
  apply all_fin
  intro i
  have h : Primrec (fun z : Key K Nat × Nat => z.1 i) := (get i).comp Primrec.fst
  apply ((Primrec.eq.comp h (Primrec.const ⊤)).or
    (Primrec.nat_lt.comp (read_pr.comp h) Primrec.snd)).of_eq
  intro z
  cases g : z.1 i <;> simp [read]
  rfl

theorem primrec_fits (K) : PrimrecRel (Fits (X:=Nat) (K:=K)) := by
  have m : PrimrecPred (fun z : Key K Nat × Nat =>
      ∀ i j : Fin K, i ≤ j → z.1 i ≤ z.1 j) := by
    apply all_fin
    intro i
    apply all_fin
    intro j
    exact guard _ (top_le.comp ((get i).comp Primrec.fst) ((get j).comp Primrec.fst))
  apply (m.and ((primrec_support K).comp Primrec.fst (Primrec.succ.comp Primrec.snd))).of_eq
  intro z
  exact ⟨fun h => ⟨fun i j l => h.1 i j l,fun i y g => Nat.le_of_lt_succ (h.2 i y g)⟩,
    fun h => ⟨fun i j l => h.1 l,fun i y g => Nat.lt_succ_of_le (h.2 i y g)⟩⟩

end OmegaY.PTO.Fair.Code
#print axioms OmegaY.PTO.Fair.Code.primrec_lt
#print axioms OmegaY.PTO.Fair.Code.primrec_fits
#print axioms OmegaY.PTO.Fair.Code.primrec_unpack
#print axioms OmegaY.PTO.Fair.Code.primrec_map

