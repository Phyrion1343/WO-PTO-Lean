import OneYTruth.OmegaPTO.RowMove
import OneYTruth.OmegaPTO.TableHeads

/-! Last real rows in a prefix and a reusable interface for re-reading
physical head columns. The bottom exponent counts from the right. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

variable {F G : Frame} {u : F.Node} {x y z : Fin F.width}
  {a b c : Row} {d e K L : Nat}

def LastRow (F : Frame) (d : Nat) (x : Fin F.width) (a : Row) : Prop :=
  ∃ u : F.Node, u.1 = x ∧ F.height u = a ∧ Below F (Row.bump a d) u

theorem bump_coeff_same (s : Row.bump a d = Row.bump b d) {i : Nat} (l : d ≤ i) :
    a.coeff i = b.coeff i := by
  have h := congrArg (fun r => Row.coeff r i) s
  rcases lt_or_eq_of_le l with lt|rfl
  · rwa [Row.coeff_bump_high lt,Row.coeff_bump_high lt] at h
  · rw [Row.coeff_bump_at,Row.coeff_bump_at] at h
    omega

theorem LastRow.occurs (h : LastRow F d x a) : Occurs F x a := by
  obtain ⟨u,c,e,b⟩ := h
  exact ⟨u,c,b.real,e⟩

theorem LastRow.lower (h : LastRow F d x a) (l : e ≤ d) : LastRow F e x a := by
  obtain ⟨u,c,rfl,b⟩ := h
  exact ⟨u,c,rfl,b.real,Row.lt_bump _ _,
    fun v hv => (Row.bump_mono_exponent _ l).trans (b.barrier _ hv)⟩

theorem LastRow.unique (h : LastRow F d x a) (k : LastRow F d x b)
    (o : F.Ordered) (s : Row.bump a d = Row.bump b d) : a = b := by
  obtain ⟨u,c,rfl,g⟩ := h
  obtain ⟨v,e,rfl,f⟩ := k
  rw [s] at g
  rw [g.unique f o (e.trans c.symm)]

theorem LastRow.peak (h : LastRow F (d+1) x a) (o : F.Ordered) : Peak F d x a := by
  refine ⟨h.occurs,?_⟩
  rintro b ⟨v,e,_,rfl⟩ s
  obtain ⟨u,c,rfl,g⟩ := h
  refine s.symm.coeff_le (g.maximal o (e.trans c.symm) ?_)
  have j : Row.jump (F.height u) (F.height v) ≤ d+1 := Row.jump_le_iff.mpr (fun i hi => s i hi)
  rw [Row.bump_eq_of_jump_le j]
  exact Row.lt_bump _ _

theorem Peak.finish (h : Peak F d x a) (n : F.Normal) :
    ∃ b, LastRow F (d+1) x b ∧ Row.bump b d = Row.bump a d := by
  obtain ⟨u,c,r,rfl⟩ := h.occurs
  obtain ⟨v,e,le,g⟩ := climb_below n r (Row.lt_bump _ (d+1))
  have j := Row.jump_le_of_lt_bump le g.lt
  have s : Stem d (F.height u) (F.height v) := fun i hi => Row.jump_le_iff.mp j i hi
  have l := h.max _ ⟨v,e.trans c,g.real,rfl⟩ s
  rw [Row.bump_eq_of_jump_le j] at g
  exact ⟨_,⟨v,e.trans c,rfl,g⟩,s.symm.bump_eq (le_antisymm l (s.coeff_le le))⟩

theorem LastRow.of_ready (n : F.Normal) (h : Ready F (Row.bump a d) x) :
    ∃ b, LastRow F d x b ∧ Row.bump b d = Row.bump a d := by
  obtain ⟨u,c,g,_⟩ := id h
  have e := h.eq_bump n.toOrdered c g
  rw [← e] at g
  exact ⟨_,⟨u,c,rfl,g⟩,e⟩

/-- Re-reading is only used before the disposable last column L.
The two functions are total to permit direct use in finite tables.
The assertions are deliberately restricted to genuine rows. -/
structure Readdress (F G : Frame) (K L : Nat) where
  source : F.Normal
  target : G.Normal
  col : Fin F.width → Fin G.width
  row : Fin F.width → Row → Row
  mono : ∀ {x y : Fin F.width}, x < y → y.val < L → col x < col y
  occurs : ∀ {x : Fin F.width} {a}, x.val < L → Occurs F x a → Occurs G (col x) (row x a)
  band : ∀ {x : Fin F.width} {a}, x.val < L → Occurs F x a → (row x a).coeff K = a.coeff K
  stem : ∀ {x : Fin F.width} {a}, x.val < L → Occurs F x a → ∀ i, K < i → (row x a).coeff i = 0
  last : ∀ {x : Fin F.width} {a d}, x.val < L → LastRow F d x a → LastRow G d (col x) (row x a)
  path : ∀ {x y : Fin F.width} {a b d}, y.val < L → LastRow F d x a → LastRow F d y b →
    Row.bump b d = Row.bump a d → Path F (Row.bump a d) x y →
    Row.bump (row y b) d = Row.bump (row x a) d ∧
      Path G (Row.bump (row x a) d) (col x) (col y)

namespace Readdress
variable (D : Readdress F G K L)

theorem route (h : LastRow F d x a) (p : Path F (Row.bump a d) x y) (l : y.val < L) :
    Path G (Row.bump (D.row x a) d) (D.col x) (D.col y) := by
  obtain ⟨b,g,e⟩ := LastRow.of_ready D.source (p.ready D.source).2
  exact (D.path l h g e p).2

theorem agree (h : LastRow F d x a) (k : LastRow F d y b)
    (e : Row.bump b d = Row.bump a d) (p : x = y ∨ Path F (Row.bump a d) x y) (l : y.val < L) :
    Row.bump (D.row y b) d = Row.bump (D.row x a) d := by
  rcases p with rfl|p
  · rw [k.unique h D.source.toOrdered e]
  · exact (D.path l h k e p).1

theorem cover (h : LastRow F (d+1) x a) (p : x = y ∨ Path F (Row.bump a d) x y)
    (l : y.val < L) : Covers G d (D.row x a) (D.col x) (D.col y) := by
  have low : x.val < L := lt_of_le_of_lt (show x.val ≤ y.val from p.elim Eq.le fun p => (p.lt D.source.toOrdered).le) l
  exact ⟨(D.last low h).peak D.target.toOrdered,p.imp (congrArg D.col)
    (fun q => D.route (h.lower (Nat.le_succ _)) q l)⟩

/-- Additional path measured from a third head. The path from the head
to the sender pins down the very same effective lower node. -/
theorem extra (h : LastRow F d x a) (p : x = y ∨ Path F (Row.bump a d) x y)
    (q : Path F (Row.bump a d) y z) (l : z.val < L) :
    Path G (Row.bump (D.row x a) d) (D.col y) (D.col z) := by
  obtain ⟨b,g,e⟩ := LastRow.of_ready D.source (q.ready D.source).1
  rw [← D.agree h g e p (lt_trans (q.lt D.source.toOrdered) l)]
  exact D.route g (e.symm ▸ q) l

end Readdress
end OmegaY.PTO
#print axioms OmegaY.PTO.Readdress.extra

