import OneYTruth.OmegaPTO.TableTop

/-!
# The terminal-marker encoding preserves strict comparison and transport

The early termination case uses the previous coordinate, which exists
whenever the larger key contains a finite label. Old and fresh copies
will subsequently use the same terms in these comparisons.
-/
namespace OmegaY.PTO.Pack
open Keys

variable {K i j x y z c u : Nat} {q t : Key K Nat} {a b : Fin K}

theorem code_strict (p : Pack) (h : Fits q x) (g : Fits t y) (l : q < t)
    (nt : t ≠ high K Nat) : p.code q < p.code t := by
  obtain ⟨a,pref,lt⟩ := l
  change q a < t a at lt
  cases e : q a with
  | top => simp [e] at lt
  | coe z =>
    rw [e] at lt
    cases v : t a with
    | coe w =>
      rw [v,WithTop.coe_lt_coe] at lt
      refine ⟨a,?_,(p.code_finite e).2.trans_lt ((p.pb lt).trans_le (p.code_finite v).1)⟩
      intro b ba
      obtain ⟨d,bd,_⟩ := finite_before h e ba.le
      have bt : t b = ↑d := (pref b ba).symm.trans bd
      exact (p.code_before bd ba e).trans (p.code_before bt ba v).symm
    | top =>
      obtain ⟨w,f⟩ := final_exists nt
      have wa : w.1 < a := by
        by_contra! bad
        obtain ⟨d,e',_⟩ := finite_before g f.1 bad
        exact WithTop.coe_ne_top (e'.symm.trans v)
      have fw : q w.1 = ↑w.2 := (pref _ wa).trans f.1
      refine ⟨w.1,?_,?_⟩
      · intro b bw
        obtain ⟨d,bd,_⟩ := finite_before g f.1 bw.le
        have bq : q b = ↑d := (pref b (bw.trans wa)).trans bd
        exact (p.code_before bq bw fw).trans (p.code_before bd bw f.1).symm
      · change p.code q w.1 < p.code t w.1
        rw [p.code_before fw wa e,p.code_final f,if_neg (lt_irrefl _),
          if_pos (show w.1.val + 1 < K by omega)]
        exact p.bp _

theorem earlier (p : Pack) (h : Fits q x) (g : Fits t y) (l : Earlier i q j t) :
    band i q < band j t ∨ band i q = band j t ∧ p.code q < p.code t := by
  rcases l with l|⟨rfl,lt⟩
  · exact .inl (band_lt l _ _)
  have nq : q ≠ high K Nat := fun eq => lt.not_ge (eq.ge.trans' (le_high _))
  by_cases nt : t = high K Nat
  · left
    rw [band,band,if_neg nq,if_pos nt]
    omega
  · exact .inr ⟨by rw [band,band,if_neg nq,if_neg nt],p.code_strict h g lt nt⟩

theorem band_map (f : Nat → Nat) (q : Key K Nat) : band i (mapKey f q) = band i q := by
  have iff : mapKey f q = high K Nat ↔ q = high K Nat := by
    constructor
    · intro e
      funext a
      have v := congrFun e a
      cases s : q a with
      | top => rfl
      | coe z => simp [mapKey,s,high] at v
    · rintro rfl
      rfl
  unfold band
  simp only [iff]

theorem code_map (p p' : Pack) (f d : Nat → Nat) (h : Fits q x)
    (hz : d 0 = 0)
    (hb : ∀ z, z ≤ x → p'.B (f z) = d (p.B z))
    (hp : ∀ z, z ≤ x → p'.P (f z) = d (p.P z)) :
    p'.code (mapKey f q) = toLex (fun a => d (p.code q a)) := by
  by_cases qh : q = high K Nat
  · rw [qh,show mapKey f (high K Nat) = high K Nat from rfl,p'.code_high,p.code_high]
    exact funext fun a => hz.symm
  obtain ⟨w,t⟩ := final_exists qh
  have tf : Final (mapKey f q) (w.1,f w.2) := by
    constructor
    · simp [mapKey,t.1]
    · intro b bw
      simp [mapKey,t.2 b bw]
  have wx := h.2 _ _ t.1
  funext a
  simp only [p'.code_final tf,Pi.toLex_apply,p.code_final t]
  by_cases l : a < w.1
  · obtain ⟨z,v,zle⟩ := finite_before h t.1 l.le
    rw [if_pos l,if_pos l]
    simp only [mapKey,v,Pi.toLex_apply,WithTop.map_coe]
    exact hb z (zle.trans wx)
  · rw [if_neg l,if_neg l]
    split
    · exact hp _ wx
    · exact hb _ wx

end OmegaY.PTO.Pack
#print axioms OmegaY.PTO.Pack.earlier
#print axioms OmegaY.PTO.Pack.code_map

