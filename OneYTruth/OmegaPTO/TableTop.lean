import OneYTruth.OmegaPTO.TableMixed
import OneYTruth.OmegaPTO.Transport

/-!
# Eliminating the terminal marker

Represent each original point by three logical points B < P < A. The
constant 0 is earlier than all B. A terminal tail tags the last finite
coordinate by using P there and throughout the tail. The completely
terminal key uses the upper sub-band and the constant word.
-/
namespace OmegaY.PTO
open Keys

structure Pack where
  B : Nat → Nat
  P : Nat → Nat
  A : Nat → Nat
  pos : ∀ x, 0 < B x
  bp : ∀ x, B x < P x
  pa : ∀ x, P x < A x
  sep : ∀ {x y}, x < y → A x < B y

namespace Pack

variable {K i j x y z : Nat} {q t : Key K Nat} {a b : Fin K}

theorem ba (p : Pack) (x) : p.B x < p.A x := (p.bp x).trans (p.pa x)
theorem strict (p : Pack) : StrictMono p.B :=
  fun x _ l => (p.ba x).trans (p.sep l)
theorem strictA (p : Pack) : StrictMono p.A :=
  fun _ y l => (p.sep l).trans (p.ba y)
theorem pb (p : Pack) (l : x < y) : p.P x < p.B y :=
  (p.pa x).trans (p.sep l)

def Final (q : Key K Nat) (w : Fin K × Nat) : Prop :=
  q w.1 = ↑w.2 ∧ ∀ b, w.1 < b → q b = ⊤

theorem Final.bound {w : Fin K × Nat} (f : Final q w) (g : q a = ↑x) : a ≤ w.1 := by
  by_contra! l
  exact WithTop.coe_ne_top (g.symm.trans (f.2 _ l))

theorem Final.unique {v w : Fin K × Nat} (f : Final q v) (g : Final q w) : v = w := by
  have eq := le_antisymm (g.bound f.1) (f.bound g.1)
  exact Prod.ext eq (WithTop.coe_eq_coe.mp (f.1.symm.trans ((congrArg q eq).trans g.1)))

theorem final_exists (h : q ≠ high K Nat) : ∃ w, Final q w := by
  classical
  let S := Finset.univ.filter (fun i => q i ≠ ⊤)
  have mem (i) : i ∈ S ↔ q i ≠ ⊤ := by simp [S]
  have ne : S.Nonempty := by
    by_contra no
    exact h (funext fun i => by
      change q i = ⊤
      by_contra l
      exact no ⟨i,(mem i).mpr l⟩)
  let l := S.max' ne
  cases e : q l with
  | top => exact ((mem l).mp (S.max'_mem ne) e).elim
  | coe x =>
    refine ⟨(l,x),e,fun i lt => ?_⟩
    by_contra no
    exact lt.not_ge (S.le_max' i ((mem i).mpr no))

theorem finite_before (h : Fits q x) (e : q b = ↑y) (l : a ≤ b) :
    ∃ z : Nat, q a = ↑z ∧ z ≤ y := by
  have le : q a ≤ q b := h.1 l
  rw [e] at le
  cases f : q a with
  | top => simp [f] at le
  | coe z => exact ⟨z,rfl,WithTop.coe_le_coe.mp (f ▸ le)⟩

theorem Final.not_high {w : Fin K × Nat} (f : Final q w) : q ≠ high K Nat := by
  intro eq
  exact WithTop.coe_ne_top (f.1.symm.trans (congrFun eq _))

open Classical in
noncomputable def band (i : Nat) (q : Key K Nat) : Nat :=
  if q = high K Nat then 2*i+1 else 2*i

def plain (p : Pack) : WithTop Nat → Nat
  | ⊤ => 0
  | (x : Nat) => p.B x

open Classical in
noncomputable def code (p : Pack) (q : Key K Nat) : Word K :=
  if h : ∃ w, Final q w then
    toLex fun i => if i < h.choose.1 then p.plain (q i)
      else if h.choose.1.val+1 < K then p.P h.choose.2 else p.B h.choose.2
  else Word.full K 0

theorem code_high (p : Pack) : p.code (high K Nat) = Word.full K 0 := by
  have no : ¬∃ w, Final (high K Nat) w := fun ⟨_,e⟩ => e.not_high rfl
  exact dif_neg no

theorem code_final (p : Pack) {w : Fin K × Nat} (f : Final q w) (a : Fin K) :
    p.code q a = if a < w.1 then p.plain (q a)
      else if w.1.val+1 < K then p.P w.2 else p.B w.2 := by
  have h : ∃ w, Final q w := ⟨_,f⟩
  simp only [code,dif_pos h,h.choose_spec.unique f,Pi.toLex_apply]

theorem code_finite (p : Pack) (e : q a = ↑x) :
    p.B x ≤ p.code q a ∧ p.code q a ≤ p.P x := by
  obtain ⟨w,f⟩ := final_exists (q := q) (by
    intro eq
    exact WithTop.coe_ne_top (e.symm.trans (congrFun eq _)))
  rw [p.code_final f]
  rcases lt_or_eq_of_le (f.bound e) with l | rfl
  · rw [if_pos l,e]
    exact ⟨le_rfl,(p.bp x).le⟩
  · have eq := WithTop.coe_eq_coe.mp (f.1.symm.trans e)
    rw [if_neg (lt_irrefl _),eq]
    split <;> exact ⟨by first | exact le_rfl | exact (p.bp x).le,
      by first | exact le_rfl | exact (p.bp x).le⟩

theorem code_before (p : Pack) (e : q a = ↑x) (l : a < b) (g : q b = ↑y) :
    p.code q a = p.B x := by
  obtain ⟨w,f⟩ := final_exists (q := q) (by
    intro eq
    exact WithTop.coe_ne_top (e.symm.trans (congrFun eq _)))
  rw [p.code_final f,if_pos (l.trans_le (f.bound g)),e]
  rfl

theorem code_fits (p : Pack) (h : Fits q x) : (p.code q).Fits (p.P x) := by
  by_cases qh : q = high K Nat
  · rw [qh,p.code_high]
    exact (Word.full_fits K 0).mono (Nat.zero_le _)
  obtain ⟨w,f⟩ := final_exists qh
  have eq (a : Fin K) (l : a < w.1) :
      p.code q a = p.plain (q a) := by rw [p.code_final f,if_pos l]
  have le (a : Fin K) (l : a ≤ w.1) : p.code q a ≤ p.code q w.1 := by
    rcases lt_or_eq_of_le l with l|rfl
    · obtain ⟨z,g,d⟩ := finite_before h f.1 l.le
      rw [p.code_before g l f.1]
      exact (p.strict.monotone d).trans (p.code_finite f.1).1
    · exact le_rfl
  have fix (a : Fin K) (l : w.1 ≤ a) : p.code q a = p.code q w.1 := by
    rw [p.code_final f,p.code_final f,if_neg l.not_gt,if_neg (lt_irrefl _)]
  have bound (a) : p.code q a ≤ p.code q w.1 :=
    (le_total a w.1).elim (le a) (fun l => (fix _ l).le)
  constructor
  · intro a b ab
    rcases lt_or_ge b w.1 with l|l
    · obtain ⟨y,e,_⟩ := finite_before h f.1 l.le
      obtain ⟨z,g,d⟩ := finite_before h e ab
      change p.code q a ≤ p.code q b
      rw [eq a (ab.trans_lt l),eq b l,e,g]
      exact p.strict.monotone d
    · exact (bound a).trans (fix b l).ge
  · intro a
    apply (bound a).trans
    apply (p.code_finite f.1).2.trans
    rcases lt_or_eq_of_le (h.2 w.1 w.2 f.1) with l|l
    · exact (p.pb l).le.trans (p.bp _).le
    · rw [l]

theorem band_lt (l : i < j) (q t : Key K Nat) : band i q < band j t := by
  unfold band
  split_ifs <;> omega

theorem band_bound (i) (q : Key K Nat) : band i q < 2*(i+1) := by
  unfold band
  split <;> omega

end Pack
end OmegaY.PTO
#print axioms OmegaY.PTO.Pack.code_fits

