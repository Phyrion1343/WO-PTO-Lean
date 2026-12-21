import OneYTruth.WeakTR.Standard

/-! The true terms are strictly increasing and cofinal in the strict initial segment at θ. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

theorem term_lt (m : ℕ) : rho (term m) < rho point :=
  (rho_lt_iff _ _).mpr (.single (step_iff_nonempty.mpr ⟨by decide, m, rfl⟩))

theorem terms_strict : StrictMono (fun m => rho (term m)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h : ExpansionPath (term (m+1)).val (term m).val :=
    expand_reaches_earlier theta (Nat.le_succ _)
  rcases h.eq_or_strictDescent with eq|d
  · have e := congrArg (fun t : ZeroY.Expr => t.values.length) eq
    change (expand theta m).values.length = (expand theta (m+1)).values.length at e
    rw [theta_width,theta_width] at e
    omega
  exact (rho_lt_iff _ _).mpr d

theorem cofinal (o : Ordinal.{0}) : o < rho point ↔ ∃ m, o < rho (term m) := by
  constructor
  · intro h
    obtain ⟨s,rfl,a⟩ := below_rho h
    rcases (path_of_strictDescent a).eq_or_first_step with e|⟨u,b,p⟩
    · have eq : s = point := Subtype.ext e
      exact (h.ne (congrArg rho eq)).elim
    obtain ⟨_,m,rfl⟩ := step_iff_nonempty.mp b
    exact ⟨m+1,(rho_le_of_path s (term m) p).trans_lt (terms_strict (Nat.lt_succ_self _))⟩
  rintro ⟨m,l⟩
  exact l.trans (term_lt m)

theorem terms_lub : IsLUB (Set.range fun m => rho (term m)) (rho point) := by
  constructor
  · rintro _ ⟨m,rfl⟩
    exact (term_lt m).le
  intro b h
  apply le_of_forall_lt
  intro o l
  obtain ⟨m,lt⟩ := (cofinal o).mp l
  exact lt.trans_le (h ⟨m,rfl⟩)

theorem point_rank : (⨆ m : ℕ, rho (term m)) = rho point :=
  terms_lub.csSup_eq (Set.range_nonempty _)

#print axioms point_rank

end OneY.WeakTR
