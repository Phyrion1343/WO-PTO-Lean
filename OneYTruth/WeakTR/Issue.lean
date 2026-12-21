import OneYTruth.WeakTR.Duo

/-! An actual g cut followed by heat at T issues a new ticket below the last copy of T. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

/-- The early program at z is preserved. All old references up to
w move into the late copy. Nothing requires a full edge from a to z or w. -/
structure Issued (s u : ZeroY.Expr) (k a x y z w : ℕ) (f : ℕ → ℕ) : Prop where
  descent : StrictDescent u s
  early : Fixes s u (last s)
  late : Carry s u (w+1) f
  fixed : ∀ i, i < a → f i = i
  terminal : last u = f w
  output : Lower u k a x y z (f a)

theorem issue (d : Duo s a x y) (r : anc s 0 y z) (l : z < w) (v : w < last s)
    (q : anc s 0 y (last s)) (k : ℕ) :
    ∃ u f, Issued s u k a x y z w f := by
  have yz := r.lt
  have ay := d.start.trans d.order
  have al := ay.trans q.lt
  obtain ⟨t,b,h,m,c⟩ := restore rfl q d.second
  have a₀ : ht t a = ht s a := (m.height al).symm
  have P : Hot t a (ht s a) x :=
    ⟨d.high,a₀,(m.topValue al).symm.trans d.head,by rw [h]; exact c⟩
  let N := k+1
  let F := P.atCol N
  let S := expand t N
  have L : 0 < N := Nat.succ_pos _
  have z' := l.trans v
  have wt := v.trans_eq h.symm
  have whole := P.whole (le_refl N)
  have u : F w < S.values.length := P.in_range le_rfl wt
  let R := crop S (F w)
  have r₀ := cropped S (F w)
  have fst : last s ≤ F a := (P.root_one.trans h).symm.trans_le (P.root_mono.monotone L)
  have aa := whole.mono ((ay.trans yz).trans l)
  have E : last s < F w := fst.trans_lt aa
  have keep : Fixes s S (last s) := combine m (frozen t N) le_rfl h.ge
  have early := combine keep r₀ (i:=last s) le_rfl (E.le.trans (Nat.le_succ _))
  have late : Carry s R (w+1) F :=
    ((whole.shorten wt).pre (combine m (show Fixes t t (last s) from
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩) v v)).after r₀
      (fun _ j => Nat.lt_succ_of_le (whole.mono.monotone (Nat.le_of_lt_succ j)))
  have pos : F a < F w+1 := aa.trans (Nat.lt_succ_self _)
  have Q : Duo R a x y := (carry_fixed early).pair d q.lt
  have edge : full S a (F a) := by
    have t := P.span L (le_refl N)
    rw [P.root_zero] at t
    exact t
  have lower : Lower R k a x y z (F a) := by
    refine ⟨⟨Q,⟨Q.order,Q.second.bottom,(keep_anc early z').mp r,z'.trans_le fst,
      (keep_anc r₀ pos).mp (P.on_path L le_rfl),
      mt (keep_anc r₀ pos).mpr (P.bypass L le_rfl d.order (q.lt.trans_eq h.symm))⟩,
      keep_full r₀ pos edge⟩,?_⟩
    have t₀ : ht R a = ht s a := (early.height al).symm
    have t₁ : ht R (F a) = ht s a+N := (r₀.height pos).symm.trans (P.root_height le_rfl)
    rw [t₀,t₁]; exact Nat.add_le_add_left (Nat.le_succ _) _
  refine ⟨R,F,strict_path b (old_nonempty P.lt) (N:=N) (path_take S _),early,late,
    fun _ j => (cut P.hit).parentCopy_good N j,?_,lower⟩
  rw [last,show R = crop S (F w) from rfl,crop_len u,Nat.add_sub_cancel]

#print axioms issue

end Seed

end OneY.WeakTR
