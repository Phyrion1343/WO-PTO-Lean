import OneYTruth.OmegaPTO.RowFields

/-! A single cut retains every right-hand field and any desired literal
field before the internal receiver. This common interface works for
ordinary payments and for all three private-package operations. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion
open Public

variable {K r n x i j : Nat} {M : Table K} {front : List Nat} {last : Nat} {A : Mountain}
  {v : Dynamics.Expr} {ha : build (front ++ [last]) = .ok A}
  {β : Row} {t c m a b u f X Y : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M}
  {s : Tracks D t x} {p : RowStep v ha β c m}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain p.B
local notation "R" => p.rightCol
local notation "h" => p.rightRow

structure Safe (s : Tracks D t x) (p : RowStep v ha β c m) : Prop where
  tail : t.val < front.length
  root : s.field c
  payee : s.field m
  low : second < β
  high : β ≤ U K r
  succ : ∃ a, β = Row.bump a 0
  intact : ∀ ⦃i a⦄, D.Uses i a → a.val+1 ≠ c.val

def Kept (s : Tracks D t x) (p : RowStep v ha β c m) (y : Fin (Frame.ofMountain p.B).width) :=
  ∃ a, s.field a ∧ (y = p.rightCol a ∨ (a < m ∧ y.val = a.val))

namespace Safe
variable (z : Safe s p) {y w : Fin (Frame.ofMountain p.B).width}

include z

theorem lim (f : s.field a) : a.val < front.length :=
  s.end_below (build_normal_of_success ha) z.tail f

theorem right_lt (fa : s.field a) (fb : s.field b) :
    R a < R b ↔ a < b := by
  rw [Fin.lt_def,p.col_val (z.lim fa),p.col_val (z.lim fb)]
  exact (old_strict _ _).lt_iff_lt

theorem early (lt : a < c) : (R a).val = a.val := by
  rw [p.col_val (lt_trans lt p.cut_lt),old_lt (show a.val < c.val from lt)]

theorem late (f : s.field a) (lt : c ≤ a) : front.length ≤ (R a).val := by
  rw [p.col_val (z.lim f),old_ge (show c.val ≤ a.val from lt)]
  have := p.cut_lt
  rw [Fin.le_def] at lt
  omega

theorem left_path {α : Row} (fb : s.field b) (path : PTO.Path F α a b)
    (ey : y.val = a.val) (ew : w.val = b.val) : PTO.Path G α y w := by
  obtain ⟨l,r,hl,hr,q⟩ := p.frozen path (z.lim fb)
  rwa [show y = l from Fin.ext (ey.trans hl.symm),show w = r from Fin.ext (ew.trans hr.symm)]

theorem left_short (f : s.field a) (ey : y.val = a.val) : Occurs G y second := by
  obtain ⟨b,l,g,q⟩ := p.shared.occurs ((z.lim f).trans_eq p.boundary.symm) (s.short f)
  exact ⟨b,Fin.ext (l.trans ey.symm),g,q⟩

theorem short (g : Kept s p y) : Occurs G y second := by
  obtain ⟨a,f,rfl|⟨_,e⟩⟩ := g
  · exact (p.right_short (s.short z.root) (z.lim f) (s.short f)).2
  · exact z.left_short f e

theorem pair (g : Kept s p y) (q : Kept s p w) (lt : y < w) :
    PTO.Path G second y w := by
  obtain ⟨a,fa,rfl|⟨am,ea⟩⟩ := g <;> obtain ⟨b,fb,rfl|⟨bm,eb⟩⟩ := q
  · exact p.stable_path (.inr (s.short z.root)) (z.lim fb)
      (s.pair fa fb ((z.right_lt fa fb).mp lt))
  · have ac : a < c := by
      by_contra! ca
      have wb := eb.trans_lt (z.lim fb)
      exact wb.not_ge (le_trans (z.late fa ca) lt.le)
    have ab : a < b := (z.early ac).symm.trans_lt (lt_of_lt_of_eq lt eb)
    exact z.left_path fb (s.pair fa fb ab) (z.early ac) eb
  · rcases lt_or_ge b c with bc|bc
    · have ab : a < b := ea.symm.trans_lt (lt_of_lt_of_eq lt (z.early bc))
      exact z.left_path fb (s.pair fa fb ab) ea (z.early bc)
    · exact (p.cross_short ea (s.short z.root) (z.lim fb) (s.pair fa z.payee am)
        z.low (bc.eq_or_lt.imp id (s.pair z.root fb))).2
  · have ab : a < b := ea.symm.trans_lt (lt_of_lt_of_eq lt eb)
    exact z.left_path fb (s.pair fa fb ab) ea eb

theorem sent (g : Kept s p y) : PTO.Path G first y (R t) := by
  obtain ⟨a,fa,rfl|⟨am,ea⟩⟩ := g
  · exact p.right_bottom z.tail (s.sent fa)
  · have nf := build_normal_of_success ha
    exact p.across ea (s.ground nf fa z.payee am)
      ((Row.lt_bump _ _).trans z.low) (.inr (s.sent z.root)) (p.right_bottom z.tail)

theorem marked (ix : i ≤ x) : PTO.Path G second (R (D.C i)) (R t) :=
  p.stable_path (.inr (s.short z.root)) z.tail (s.marked ix)

theorem technical (l : i < n) : Technical G (R (D.C i)) (h (D.C i) (s.gear i)) :=
  p.finite_transport z.succ.choose_spec (z.lim (s.semantic l)) (s.technical l)

theorem full (l : i < n) (g : Kept s p y) (lt : R (D.C i) < y) :
    PTO.Path G (Row.bump (h (D.C i) (s.gear i)) 0) (R (D.C i)) y := by
  obtain ⟨a,fa,rfl|⟨_,ea⟩⟩ := g
  · exact p.technical_path (s.technical l) (z.lim fa)
      (s.full l fa ((z.right_lt (s.semantic l) fa).mp lt))
  · have ic : D.C i < c := by
      by_contra! ca
      exact (ea.trans_lt (z.lim fa)).not_ge (le_trans (z.late (s.semantic l) ca) lt.le)
    have ia : D.C i < a := (z.early ic).symm.trans_lt (lt_of_lt_of_eq lt ea)
    rw [p.fixed ic (s.technical l).last.occurs]
    exact z.left_path fa (s.full l fa ia) (z.early ic) ea

end Safe
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Safe.full

