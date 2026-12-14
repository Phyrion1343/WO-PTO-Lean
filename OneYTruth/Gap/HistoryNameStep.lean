import OneYTruth.Gap.HistoryOmega
import OneYTruth.Gap.Closure

/-!
# The actual stage of the fixed-formula comprehensions in a name diagram

A standard formula may use the distinguished variable at many free
indices. We collapse all those variables onto slot zero by a fresh
renaming. Skipping this step would leave some variables fixed when
the candidate member changed.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Levels.History Formula Function Parse Truth
open Certificates
attribute [local instance] indexOrder

variable {U W X F J Y N : Type} {V : ℕ → U → U → Prop} {T T' : ℕ → W → W → Prop}
  {H : HeadData V} {k : ℕ} {p : Formula}

theorem rename (m : Matrix false p) (f : ℕ → ℕ) (b : ℕ) (l : ∀ j, f j < b) :
    ∃ q, Matrix false q ∧ Ren f id p q := by
  induction m generalizing f b with
  | eq => exact ⟨_,.eq _ _,.eq⟩
  | mem => exact ⟨_,.mem _ _,.rel⟩
  | neg _ ih =>
    obtain ⟨_,e,r⟩ := ih f b l
    exact ⟨_,.neg e,.neg r⟩
  | both _ _ ih jh =>
    obtain ⟨_,e,r⟩ := ih f b l
    obtain ⟨_,a,t⟩ := jh f b l
    exact ⟨_,.both e a,.and r t⟩
  | exists' x _ _ ih =>
    obtain ⟨_,e,r⟩ := ih (update f x b) (b+1) (by
      intro i
      by_cases h : i = x
      · subst i; simp
      rw [update_of_ne h]
      exact (l i).trans (Nat.lt_succ_self _))
    exact ⟨_,.exists' _ rfl e,.ex (fun i _ _ => (l i).ne) r⟩
  | bd x y _ _ ih =>
    obtain ⟨_,e,r⟩ := ih (update f x b) (b+1) (by
      intro i
      by_cases h : i = x
      · subst i; simp
      rw [update_of_ne h]
      exact (l i).trans (Nat.lt_succ_self _))
    exact ⟨_,.exists' _ rfl (.both (.mem _ _) e),.ex (fun i _ _ => (l i).ne) (.and .rel r)⟩

theorem membership_congr (m : Matrix false p) (e : Mem T = Mem T') (σ : ℕ → W) :
    EdgeCode.Sat T p σ ↔ EdgeCode.Sat T' p σ := by
  induction m generalizing σ with
  | eq => rfl
  | mem => simp only [EdgeCode.Sat,bel,Real,show T 0 = T' 0 from e]
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | exists' _ _ _ ih => exact exists_congr fun _ => ih _
  | bd _ _ _ _ ih =>
    simp only [EdgeCode.Sat,bounded,bel,Real,show T 0 = T' 0 from e]
    exact exists_congr fun _ => and_congr Iff.rfl (ih _)

variable [LinearOrder N] {I : Type} [LinearOrder I]
  {S : Names.System I X} {A : Data I S.Obj F J Y N} {i j : I}
  {P : ℕ → S.Obj → S.Obj → Prop} {r : Entry S.Obj F Y}

theorem at_next (C : NotationAt S A i r) (l : i < j) (m : Matrix false p)
    (σ : ℕ → S.level i) :
    ∃ y ∈ S.level j, ∀ x, S.mem x y ↔
      ∃ z : S.level i, z.val = x ∧ NotationAt.holds S i (update σ 0 z) p := by
  let n := max 1 p.bound
  have pos : 0 < n := by unfold n; omega
  have b : p.bound ≤ n := le_max_right _ _
  obtain ⟨v,h⟩ := C.pack n σ
  obtain ⟨t,a,desc⟩ := C.gen.build _ _ (C.legal h p m b)
  refine ⟨S.name t,⟨_,a.trans_lt l,rfl⟩,fun x => ?_⟩
  have hn := C.gen.names (j := i) desc x
  rw [C.gen.members] at hn
  rw [hn,C.slot]
  constructor
  · rintro ⟨k,w,_,u,rw⟩
    rw [C.gen.dom] at k
    exact ⟨⟨x,k⟩,rfl,(C.truth m b (C.put h 0 pos ⟨x,k⟩ w u)).mp rw⟩
  · rintro ⟨z,rfl,hz⟩
    obtain ⟨w,u⟩ := (RowModel A i r).exists_update v (C.idx 0) z.val
    have t := C.put h 0 pos z w u
    exact ⟨C.gen.dom.symm ▸ z.property,w,(C.legal t p m b).1,u,(C.truth m b t).mpr hz⟩

theorem Diagram.fromRows (member : Mem P = S.mem) (next : ∀ i : I, ∃ j, i < j)
    (rows : ∀ i, ∃ r, Nonempty (NotationAt S A i r)) (least : S.Minima) :
    Diagram S P := by
  refine ⟨member,next,?_,least⟩
  intro i j l p m σ
  obtain ⟨_,⟨C⟩⟩ := rows i
  exact at_next C l m σ

namespace Presented
variable (B : Diagram S P)
include B

def Shows (P : ℕ → W → W → Prop) (a : W) (d : Set W) :=
  ∀ z, Mem P z a ↔ z ∈ d

theorem make (l : i < j) (ne : (S.level i).Nonempty) :
    ∃ y ∈ S.level j, Shows P y (S.level i) := by
  obtain ⟨x,m⟩ := ne
  obtain ⟨y,h,d⟩ := B.define l (.eq 0 0) (fun _ => ⟨x,m⟩)
  refine ⟨_,h,fun z => ?_⟩
  rw [B.member,d]
  exact ⟨fun ⟨u,e,_⟩ => e ▸ u.property,fun t => ⟨⟨z,t⟩,rfl,rfl⟩⟩

theorem restricted (l : i < j) (d : Set S.Obj) (eq : d = S.level i) (m : Matrix false p)
    (σ : ℕ → d) :
    ∃ y ∈ S.level j, ∀ x, Mem P x y ↔ ∃ z : d, z.val = x ∧
      EdgeCode.Sat (fun n u v => P n u.val v.val) p (update σ 0 z) := by
  subst d
  obtain ⟨y,h,t⟩ := B.define l m σ
  refine ⟨_,h,fun z => ?_⟩
  rw [B.member,t]
  refine exists_congr fun x => and_congr Iff.rfl (membership_congr m ?_ _)
  funext a b
  exact (congrFun (congrFun B.member a.val) b.val).symm

variable {a b : S.Obj}

theorem parameter (l : i < j) (s : Shows P a (S.level i)) (t : Shows P b (S.level j))
    (m : Matrix false p) (σ : ℕ → Inside P a)
    (env : Inside P a → ℕ → Inside P a) (f : ℕ → ℕ) (small : ∀ j, f j < 10)
    (e : ∀ x j, env x j = update σ 0 x (f j)) :
    ∃ g, Mem P g b ∧ ∀ z, Mem P z g ↔
      ∃ x : Inside P a, x.val = z ∧ EdgeCode.Sat (inner P a) p (env x) := by
  obtain ⟨q,n,r⟩ := rename m f 10 small
  obtain ⟨g,h,d⟩ := restricted B l {x | Mem P x a} (Set.ext s) n σ
  refine ⟨g,(t _).mpr h,fun z => (d z).trans ?_⟩
  exact exists_congr fun x => and_congr Iff.rfl
    (r.transfer (fun j _ => e x j) (fun _ _ => rfl)).symm

theorem step (l : i < j) (s : Shows P a (S.level i)) (t : Shows P b (S.level j)) :
    Step P a b := by
  refine ⟨?_,?_,?_⟩
  · intro x h y m
    rw [B.member] at m
    exact (s _).mpr (S.transitive m ((s _).mp h))
  · intro u q m
    refine parameter B l s t m (fun _ => u) (fun x => singletonEnv x u)
      (fun n => if n = 8 then 8 else 0) (by intro n; split <;> decide) ?_
    intro x n
    by_cases e : n = 8 <;> simp [singletonEnv,e]
  · intro u v q m
    refine parameter B l s t m (update (fun _ => u) 9 v) (fun x => twoEnv x u v)
      (fun n => if n = 9 then 9 else if n = 8 then 8 else 0)
      (by intro n; split_ifs <;> decide) ?_
    intro x n
    by_cases e : n = 9 <;> by_cases r : n = 8 <;> simp [twoEnv,singletonEnv,e,r]
end Presented
#print axioms Presented.step
end OmegaY.PTO.Gap.Thin.HeadClock
