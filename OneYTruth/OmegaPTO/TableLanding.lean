import OneYTruth.OmegaPTO.TableSelf
import OneYTruth.OmegaPTO.RowStep

/-!
# Native landing of a MAX payment

The path out of the sender and the path out of a fresh ticket both
reach the actual boundary column of the one-copy expansion. In the
second half, a path at any higher row suffices once the first half has
made the requested row ready at that boundary.
-/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)

variable {K r n k i x y c u : Nat} {M : Table K}
  {s H : Word K} {j l b : Fin K} {front : List Nat} {last : Nat}
  {A : Mountain} {v : Expr} {ha : build (front ++ [last]) = .ok A}
  (D : Ledger (Frame.ofMountain A) r n M)
local notation "F" => (Frame.ofMountain A)

theorem lands (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
    (g : Dynamics.Generated v) (ev : v.val = front ++ [last])
    {z : Fin (Frame.ofMountain A).width} (ext : z.val = front.length)
    (track : PTO.Path F (Row.bump 1 0) (D.C u) z) :
    Nonempty (RowStep v ha (D.beta k H c b) (D.C c) (D.C u)) :=
  row_step g ev ha ext (D.exact_path pay.kr pay.cu pay.un pay.pay b lastKey) track

theorem first_leg (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
    (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (p : fire M c u k H i x (old c u y) = ↑s) (hs : D.Live i s x) :
    ∃ a : Fin (Frame.ofMountain step.B).width, a.val = (D.C x).val ∧
      PTO.Path (Frame.ofMountain step.B) (D.beta i s x b) a step.j := by
  have nf := build_normal_of_success ha
  obtain ⟨e,low,_⟩ := pay.source_price ir cx xu cy yn p
  have src := D.read nf ir e xu hs lastKey
  have ctrl := D.live_exact pay.kr pay.cu pay.un pay.pay
  apply step.lower _ _ _ src
  rcases low with ik|⟨rfl,lt⟩
  · exact D.beta_lower ir pay.kr hs ctrl ik _ _
  · have leg : Edge n M i H c u := ⟨pay.cu.le,pay.un,pay.fits,pay.pay.ge⟩
    obtain ⟨su,a⟩ := D.live_transfer ir e hs
    obtain ⟨hu,d⟩ := D.live_transfer ir leg ctrl
    rw [a,d]
    exact D.beta_strict nf ir su hu lt lastKey

theorem anchor_leg (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
    (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (p : fire M c u k H i x (old c u y) = ↑s) (hs : D.Live i s x)
    (fresh : c ≤ s j) (jl : j ≤ l) :
    ∃ a : Fin (Frame.ofMountain step.B).width,
      a.val = (D.T i l (Word.head l s) x).val ∧
      PTO.Path (Frame.ofMountain step.B) (D.beta i s x l) a step.j := by
  have nf := build_normal_of_success ha
  obtain ⟨e,low,_⟩ := pay.source_price ir cx xu cy yn p
  have lt := D.mixed_below nf pay ir e hs low fresh jl lastKey
  have path : PTO.Path F (D.beta i s x l) (D.T i l (Word.head l s) x) (D.C u) := by
    obtain ⟨act,t,r⟩ := D.coherent ir (hs l) (pay.prefix_source ir e l)
    have le : D.T i l (Word.head l s) x ≤ D.C x :=
      (D.full ir (hs l)).leg.elim Eq.le fun v => (v.lt nf.toOrdered).le
    have neq := (le.trans_lt (D.pos xu pay.un)).ne
    rw [beta,row,t,r]
    exact (D.full ir act).leg.resolve_left (t ▸ neq)
  exact step.lower _ _ lt path

/-- The output path is at exactly the left row. The right row is
permitted to have increased during transport. -/
theorem splice_path {G : Frame} {α β : Row} {a z t : Fin G.width} (g : G.Normal)
    (h : PTO.Path G α a z) (le : α ≤ β) (leg : z = t ∨ PTO.Path G β z t) :
    PTO.Path G α a t := by
  rcases leg with rfl|q
  · exact h
  rcases lt_or_eq_of_le le with l|rfl
  · exact h.trans (q.descend g (h.ready g).2 l)
  · exact h.trans q

theorem crossed (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
    (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (p : fire M c u k H i x (old c u y) = ↑s) (hs : D.Live i s x)
    {z : Fin (Frame.ofMountain step.B).width} {β : Row}
    (le : D.beta i s x b ≤ β)
    (leg : step.j = z ∨ PTO.Path (Frame.ofMountain step.B) β step.j z) :
    ∃ a : Fin (Frame.ofMountain step.B).width, a.val = (D.C x).val ∧
      PTO.Path (Frame.ofMountain step.B) (D.beta i s x b) a z := by
  obtain ⟨a,v,h⟩ := D.first_leg pay lastKey step ir cx xu cy yn p hs
  exact ⟨a,v,splice_path (build_normal_of_success step.run) h le leg⟩

end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.lands
#print axioms OmegaY.PTO.Table.Ledger.anchor_leg
#print axioms OmegaY.PTO.Table.Ledger.crossed

