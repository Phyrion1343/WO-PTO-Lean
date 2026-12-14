import OneYTruth.Gap.EarlyBirth

/-!
# Total interpretation of old payloads

A payload not in any certified successor level at the given address
denotes the empty set. This convention makes the definition independent
of V=L and permits no circular well-formedness test of names.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullTriangle HullCatalog
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  (H : HeadData V) (vl : Constructible Truth.checks (part V))

def EarlyGood (i : O H) (x : Old V) : Prop :=
  ∃ a d t, HullCatalog.Run H (next H i) a d t ∧ Mem (part V) x a

open Classical in
noncomputable def EarlyOut (i : O H) (x : Old V) : Old V :=
  if EarlyGood H i x then x else obj H (zero H)

theorem earlyGood_iff (i : O H) (x : Old V) :
    EarlyGood H i x ↔ Mem (part V) x (EarlyNext H vl i) := by
  constructor
  · rintro ⟨a,d,t,h,m⟩
    rwa [EarlyNext,early_eq H vl h]
  intro m
  obtain ⟨d,t,h⟩ := early_spec H vl (next H i)
  exact ⟨_,_,_,h,m⟩

theorem earlyOut_mem (i : O H) (x : Old V) :
    Mem (part V) (EarlyOut H i x) (EarlyNext H vl i) := by
  unfold EarlyOut
  split
  · next h => exact (earlyGood_iff H vl i x).mp h
  exact early_empty H vl i

theorem earlyOut_eq (i : O H) (x : Old V) :
    EarlyOut H i x = x ↔ Mem (part V) x (EarlyNext H vl i) := by
  refine ⟨fun h => h ▸ earlyOut_mem H vl i x,fun h => ?_⟩
  exact if_pos ((earlyGood_iff H vl i x).mpr h)

theorem earlyOut_at (x : Old V) : EarlyOut H (earlyBirth H vl x) x = x :=
  (earlyOut_eq H vl _ x).mpr (earlyBirth_spec H vl x).1

theorem earlyOut_eq_empty (i : O H) {x : Old V} (m : ¬Mem (part V) x (EarlyNext H vl i)) :
    EarlyOut H i x = obj H (zero H) :=
  if_neg (fun h => m ((earlyGood_iff H vl i x).mp h))

theorem earlyOut_child {i : O H} {x y : Old V}
    (m : Mem (part V) y (EarlyOut H i x)) : earlyBirth H vl y < i :=
  (early_iff H vl y i).mp (early_members H vl (earlyOut_mem H vl i x) m)

variable {σ : ℕ → Old V} {D : (Old V → Prop) → Prop} {ζ : ℕ → Old V → Prop}

theorem earlyRun_real {i : O H} (h : σ 3 = obj H i) :
    earlyCode.Real (part V) D σ ζ ↔ ∃ d t, HullCatalog.Run H i (σ 4) d t := by
  simp (disch := decide) only [earlyCode,Real,Levels.history_real (Truth.checked _),
    Levels.atRow_real,update_self,update_of_ne,h]
  exact ⟨fun ⟨c,g,a,d,t,r,q⟩ => ⟨d,t,c,g,a,r,q⟩,fun ⟨d,t,c,g,a,r,q⟩ => ⟨c,g,a,d,t,r,q⟩⟩

theorem earlyNextRun_real {i : O H} (h : σ 8 = obj H i) :
    earlyNextCode.Real (part V) D σ ζ ↔ ∃ d t, HullCatalog.Run H (next H i) (σ 4) d t := by
  simp (disch := decide) only [earlyNextCode,Real,Check.succ_real,update_self,update_of_ne,h]
  have iff := earlyRun_real H (i := next H i) (σ := update σ 3 (obj H (next H i)))
    (D := D) (ζ := ζ) (update_self _ _ _)
  rw [update_of_ne (by decide : (4 : ℕ) ≠ 3)] at iff
  constructor
  · rintro ⟨j,p,r⟩
    obtain rfl : j = obj H (next H i) :=
      Image.ext H.model fun x => (p x).trans (succ H i x).symm
    exact iff.mp r
  exact fun e => ⟨_,succ H i,iff.mpr e⟩

theorem earlyNextRun_def {i : X → O H} {a : X → Old V}
    (l : Term Γ (fun z => mark (i z))) (w : Term Γ (fun z => (a z).val)) :
    Def V Γ (fun z => ∃ d t, HullCatalog.Run H (next H (i z)) (a z) d t) := by
  let τ := fun n (z : X) => if n = 8 then obj H (i z) else a z
  have ok (n) : Term Γ (fun z => (τ n z).val) := by
    unfold τ; split_ifs <;> first | exact l | exact w
  exact (Def.head H earlyNextCode_matrix τ ok).congr fun z => earlyNextRun_real H (i := i z) rfl

theorem earlyOut_def {i : X → O H} {x y : X → Old V}
    (l : Term Γ (fun z => mark (i z))) (w : Term Γ (fun z => (x z).val))
    (r : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => EarlyOut H (i z) (x z) = y z) := by
  have p : Def V Γ (fun z => EarlyGood H (i z) (x z)) := by
    have b : Def V Γ (fun z => ∃ a, (∃ d t, HullCatalog.Run H (next H (i z)) a d t) ∧ Mem (part V) (x z) a) := by
      refine exOld H ?_
      intro Y Δ π k a e
      exact (earlyNextRun_def H (i := i ∘ π) (k.term l) e).and (mem_old_def (k.term w) e)
    exact b.congr fun _ => exists_congr fun _ =>
      ⟨fun ⟨⟨d,t,h⟩,m⟩ => ⟨d,t,h,m⟩,fun ⟨d,t,h,m⟩ => ⟨⟨d,t,h⟩,m⟩⟩
  let u := fun _ : X => obj H (zero H)
  have z : Term Γ (fun t => (u t).val) := Term.const _
  refine ((p.and (eq_old_def w r)).or (p.neg.and (eq_old_def z r))).congr fun t => ?_
  unfold EarlyOut
  split <;> simp_all only [true_and,false_and,or_false,false_or,not_true_eq_false,
    not_false_eq_true,u]

#print axioms earlyOut_child
#print axioms earlyOut_def
end OmegaY.PTO.Gap.Thin.HeadClock
