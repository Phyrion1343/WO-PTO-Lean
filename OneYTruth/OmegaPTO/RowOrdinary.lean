import OneYTruth.OmegaPTO.RowLocal
import OneYTruth.OmegaPTO.TableOutput

/-! The semantic cut is above every technical price and below the
issuing row. The new semantic points therefore saturate to all right
fields through the old cut point, whose new price is strictly larger. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion
open Public

variable {K r n x i j k c u : Nat} {M : Table K} {front : List Nat} {last : Nat} {A : Mountain}
  {v : Dynamics.Expr} {ha : build (front ++ [last]) = .ok A}
  {β : Row} {t a b : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M} {H : Word K}
  {s : Tracks D t x} {p : RowStep v ha β (D.C c) (D.C u)}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain p.B
local notation "R" => p.rightCol
local notation "L" => localCol p
local notation "h" => p.rightRow
local notation "N" => n+(u-c)
local notation "M₁" => fire M c u k H

theorem band_above (pos : 0 < K) {a b : Row} (band : InBand K i b) (low : finiteHeight a) :
    a < b := by
  have eq (d) (kd : K ≤ d) : a.coeff d = 0 :=
    (Row.jump_le_iff.mp (finite_iff.mp low) _ (pos.trans_le kd)).symm.trans (Row.coeff_zero d)
  exact Row.lt_iff.mpr ⟨K,fun _ l => (eq _ l.le).trans (band.2 _ l).symm,
    by rw [eq _ le_rfl,band.1]; omega⟩

include s in
theorem price_bounds (pay : Payment r n M c u k H) (b : Fin K) :
    InBand K k (D.beta k H c b) ∧ D.beta k H c b < U K r := by
  have l := D.live_exact pay.kr pay.cu pay.un pay.pay
  have g : InBand K k (D.beta k H c b) := ⟨D.beta_band pay.kr l _,D.beta_stem pay.kr l _⟩
  have q := U_band s.positive r
  exact ⟨g,Row.lt_iff.mpr ⟨K,fun _ lt => (g.2 _ lt).trans (q.2 _ lt).symm,
    by rw [g.1,q.1]; exact Nat.succ_lt_succ pay.kr⟩⟩

theorem ordinary (s : Tracks D t x) (pay : Payment r n M c u k H) {b : Fin K}
    (lastKey : b.val+1=K) (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (tail : t.val < front.length) : Safe s step := by
  obtain ⟨g,q⟩ := s.price_bounds pay b
  exact ⟨tail,s.semantic (pay.cu.trans pay.un),s.semantic pay.un,
    band_above s.positive g (finite_next (finite_next finite_base)),q.le,
    ⟨D.row k H c b,by rw [beta,show degree b = 0 by unfold degree; omega]⟩,
    fun {_ _} e => s.intact_head (build_normal_of_success ha) ⟨pay.cu.trans pay.un,.inl rfl⟩ e⟩

namespace Safe
variable (z : Safe s p) (pay : Payment r n M c u k H)
  {y w : Fin (Frame.ofMountain p.B).width}

include z pay

theorem local_mark (lo : i < u) (l : i ≤ old c u x) (ew : w.val = (D.C i).val) :
    PTO.Path G second w (R t) := by
  rcases lt_or_ge i c with lt|le
  · have ix : i ≤ x := (old_strict c u).le_iff_le.mp (by rw [old_lt lt]; exact l)
    rw [show w = R (D.C i) from Fin.ext (ew.trans (z.early (D.pos lt (pay.cu.trans pay.un))).symm)]
    exact z.marked ix
  · have cx : c ≤ x := by
      by_contra! xc
      rw [old_lt xc] at l
      omega
    exact (p.cross_short ew (s.short z.root) z.tail
      (s.pair (s.semantic (lo.trans pay.un)) z.payee (D.pos lo pay.un))
      z.low (.inr (s.marked cx))).2

theorem local_full (g : InBand K k β) (lo : i < u) (ew : w.val = (D.C i).val)
    (keep : Kept s p y) (lt : w < y) :
    PTO.Path G (Row.bump (s.gear i) 0) w y := by
  have l := lo.trans pay.un
  have ng := build_normal_of_success p.run
  have localPath {a : Fin (F).width} (fa : s.field a) (e : y.val = a.val) :
      PTO.Path G (Row.bump (s.gear i) 0) w y :=
    z.left_path fa (s.full l fa (ew.symm.trans_lt (lt_of_lt_of_eq lt e))) ew e
  obtain ⟨a,f,rfl|⟨_,e⟩⟩ := keep
  · rcases lt_or_ge a (D.C c) with ac|ac
    · exact localPath f (z.early ac)
    have low := band_above s.positive g (finite_next (s.technical l).low)
    obtain ⟨v',ev,q⟩ := p.lower _ _ low (s.full l z.payee (D.pos lo pay.un))
    rw [← p.mapped_cut,show v'=w from Fin.ext (ev.trans ew.symm)] at q
    rcases ac.eq_or_lt with e|l'
    · rw [← e]; exact q
    have tech := z.local_technical l ew
    have oldt := z.technical (pay.cu.trans pay.un)
    have more := z.full (pay.cu.trans pay.un) (y:=R a) ⟨_,f,.inl rfl⟩
      (p.right_mono l' (z.lim f))
    exact q.trans (more.descend ng (q.ready ng).2 (tech.strict oldt ng q))
  · exact localPath f e

end Safe
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Safe.local_full

