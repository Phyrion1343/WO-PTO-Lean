import OmegaY.Expansion.WellFounded
import OneYTruth.ACA

/-! Ranks in the verified weak-magma, no-extraction implementation.
The seed index D denotes the actual list [1, D+2]. -/
namespace OmegaY.PTO
open Expansion Dynamics Ordinal
open scoped Ordinal

def Before (s t : GeneratedExpr) := Dynamics.Lex s.val t.val

instance generated_order : IsWellOrder GeneratedExpr Before :=
  omegaY_generated_isWellOrder

noncomputable def omegaType : Ordinal.{0} := type Before
noncomputable def rho (s : GeneratedExpr) : Ordinal.{0} := typein Before s
def root (D : Nat) : GeneratedExpr := ⟨seed D, generated_seed D⟩
noncomputable def b (D : Nat) : Ordinal.{0} := rho (root D)

noncomputable def child (s : GeneratedExpr) (n : Nat) : GeneratedExpr :=
  ⟨Dynamics.next s.val n, s.property.next n⟩

@[simp] theorem root_values (D : Nat) : (root D).val.val = [1,D+2] := rfl

theorem rho_lt (s : GeneratedExpr) : rho s < omegaType := typein_lt_type _ _

theorem rho_lt_iff (s t : GeneratedExpr) : rho s < rho t ↔ Desc s.val t.val :=
  (typein_lt_typein Before).trans (generated_order_iff omegaY_step_wellFounded s t)

theorem before_iff (s t : GeneratedExpr) : Before s t ↔ Desc s.val t.val :=
  generated_order_iff omegaY_step_wellFounded s t

/-- In particular the root is excluded from the indicated descendant order. -/
theorem strict_descendants (D : Nat) :
    ∃ h : IsWellOrder _ (Subrel Before (fun s => Desc s.val (seed D))),
      @type _ _ h = b D := by
  have e : (fun s : GeneratedExpr => Desc s.val (seed D)) = (Before · (root D)) :=
    funext fun s => propext (before_iff s (root D)).symm
  rw [e]
  exact ⟨inferInstance,type_subrel _ _⟩

theorem below {a : Ordinal.{0}} {s : GeneratedExpr} (h : a < rho s) :
    ∃ t : GeneratedExpr, rho t = a ∧ Desc t.val s.val := by
  obtain ⟨t,rfl⟩ := typein_surj Before (h.trans (rho_lt s))
  exact ⟨t,rfl,(rho_lt_iff t s).mp h⟩

theorem rho_le_path {s t : GeneratedExpr} (h : Dynamics.Path s.val t.val) : rho t ≤ rho s := by
  rcases h.eq_or_desc with e|l
  · exact (congrArg rho (Subtype.ext e)).le
  · exact ((rho_lt_iff _ _).mpr l).le

theorem child_lt (s : GeneratedExpr) (h : s.val.val ≠ []) (n : Nat) :
    rho (child s n) < rho s :=
  (rho_lt_iff _ _).mpr (.single ⟨h,n,rfl⟩)

theorem child_mono (s : GeneratedExpr) : Monotone (fun n => rho (child s n)) :=
  fun _ _ h => rho_le_path (earlier_branch _ h)

theorem first_cofinal (s : GeneratedExpr) (h : s.val.val ≠ []) :
    IsLUB (Set.range (fun n => Order.succ (rho (child s n)))) (rho s) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact Order.succ_le_iff.mpr (child_lt s h i)
  · intro c hc
    apply le_of_forall_lt
    intro a l
    obtain ⟨t,rfl,p⟩ := below l
    rcases (Dynamics.Path.of_desc p).eq_or_first_step with e|⟨x,⟨_,n,rfl⟩,q⟩
    · exact (ne_of_lt l (congrArg rho (Subtype.ext e))).elim
    · exact lt_of_lt_of_le (Order.lt_succ_of_le (rho_le_path (s:=child s n) (t:=t) q))
        (hc ⟨n,rfl⟩)

theorem b_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (rho_lt_iff _ _).mpr (.single ⟨seed_nonempty _,1,seed_step _⟩)

theorem seeds_cofinal (offset : Nat) :
    IsLUB (Set.range (fun n => b (n+offset))) omegaType := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact (rho_lt (root _)).le
  · intro c hc
    apply le_of_forall_lt
    intro a h
    obtain ⟨s,rfl⟩ := typein_surj Before h
    obtain ⟨i,p⟩ := s.property
    exact lt_of_lt_of_le ((rho_le_path (s:=root i) (t:=s) p).trans_lt
      (b_strict (show i < i+1+offset by omega))) (hc ⟨i+1,rfl⟩)

theorem omegaType_eq : omegaType = ⨆ K : Nat, b (K+1) :=
  (seeds_cofinal 1).ciSup_eq.symm

end OmegaY.PTO
#print axioms OmegaY.PTO.strict_descendants
#print axioms OmegaY.PTO.first_cofinal
#print axioms OmegaY.PTO.omegaType_eq
