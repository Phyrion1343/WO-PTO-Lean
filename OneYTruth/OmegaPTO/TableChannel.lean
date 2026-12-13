import OneYTruth.OmegaPTO.TablePartial

/-!
# Two ways of reading a ticket

A point of the output may be an unchanged left point or an old point
whose coordinates have shifted. A ticket containing a new name may
be needed at an old point. It is then read from a left representative
in its component, and its full path is provided by the mixed lemma.
-/
namespace OmegaY.PTO.Table
open Geometry Geometry.Frame
open scoped Classical
noncomputable section

variable {F G : Frame} {K r n i k x y z a c u : Nat} {M : Table K}
  {s t m H : Word K} {j l b : Fin K}

namespace Payment
variable (p : Payment r n M c u k H)
include p

theorem pure_old (ir : i < r)
    (e : Joined (n+(u-c)) (fire M c u k H) i (Word.shift c u s) (old c u x) (old c u y)) :
    Joined n M i s x y := by
  by_cases g : ∃ j, c ≤ s j
  · obtain ⟨j,l⟩ := g
    exact (p.old_only ir _ l).mp e
  push Not at g
  have eq : Word.shift c u s = s := funext fun j => old_lt (g j)
  rw [eq] at e
  obtain ⟨z,zx,zy⟩ := e
  by_cases zc : z < c
  · have w := p.right_component (a:=x) (b:=y) ir zx.2.2.1 (zc.trans p.cu)
    rw [show Word.cut c s = s from funext fun j => min_eq_left (g j).le] at w
    exact w.mp ⟨z,zx,zy⟩
  by_cases zu : z < u
  · have w := p.right_component (a:=x) (b:=y) ir zx.2.2.1 zu
    rw [show Word.cut c s = s from funext fun j => min_eq_left (g j).le] at w
    exact w.mp ⟨z,zx,zy⟩
  obtain ⟨w,_,_,rfl⟩ := tail_old p.cu (le_of_not_gt zu) (zx.1.trans_lt zx.2.1)
  rw [← eq] at zx zy
  exact ⟨w,(p.real_old_edge ir).mp zx,(p.real_old_edge ir).mp zy⟩

theorem layout (ir : i < r) (xy : x < y) (yn : y < n+(u-c))
    (e : fire M c u k H i x y = ↑s) :
    (y < u ∧ M i x y = ↑s) ∨
    (∃ a b t, a < b ∧ b < n ∧ x = old c u a ∧ y = old c u b ∧
      s = Word.shift c u t ∧ M i a b = ↑t) ∨
    (∃ b, c ≤ x ∧ x < u ∧ c ≤ b ∧ b < n ∧ y = old c u b) := by
  by_cases yu : y < u
  · exact .inl ⟨yu,by rwa [fire_internal yu] at e⟩
  obtain ⟨b,cb,bn,rfl⟩ := tail_old p.cu (le_of_not_gt yu) yn
  by_cases g : c ≤ x ∧ x < u
  · exact .inr (.inr ⟨b,g.1,g.2,cb,bn,rfl⟩)
  have ex : ∃ a, x = old c u a := by
    by_cases xc : x < c
    · exact ⟨x,(old_lt xc).symm⟩
    obtain ⟨a,_,_,eq⟩ := tail_old p.cu (by omega : u ≤ x) (xy.trans yn)
    exact ⟨a,eq⟩
  obtain ⟨a,rfl⟩ := ex
  have ab := (old_strict c u).lt_iff_lt.mp xy
  rw [p.toValid.fire_old p.cu ir ab.le bn] at e
  cases v : M i a b using WithBot.recBotCoe with
  | bot => simp [v,Price.shift] at e
  | coe t =>
    simp only [v,Price.shift,WithBot.map_coe,WithBot.coe_eq_coe] at e
    exact .inr (.inl ⟨_,_,_,ab,bn,rfl,rfl,e.symm,v⟩)

end Payment
namespace Ledger

/-- Everything needed from the executable native step for gluing two
copies of a prepared ledger. The older copy already includes all the
rows reread at their transported addresses. -/
structure Bridge (D : Ledger F r n M) (E : Ledger G r n M) (k c u : Nat) (H : Word K) where
  pay : Payment r n M c u k H
  clean : D.Disciplined
  prepared : D.Prepared k c u H
  target : E.Disciplined
  nf : F.Normal
  ng : G.Normal
  C : Nat → Fin G.width
  pos : ∀ ⦃x y⦄, x < y → y < n+(u-c) → C x < C y
  L : Fin F.width → Fin G.width
  left : ∀ ⦃x⦄, x < u → C x = L (D.C x)
  right : ∀ ⦃x⦄, x < n → C (old c u x) = E.C x
  place : ∀ ⦃a : Fin F.width⦄, a < D.C u → (L a).val = a.val
  fence : ∀ ⦃a : Fin F.width⦄, a < D.C u → L a < E.C c
  literal : ∀ ⦃a b : Fin F.width⦄ ⦃d z⦄, b < D.C u →
    Covers F d z a b → Covers G d z (L a) (L b)
  seen : ∀ ⦃i x⦄, i < r → x < u → ∃ a, Occurs G (C x) a ∧ InBand K i a
  active : E.active = D.active
  fixed : ∀ ⦃i j s x⦄, i < r → D.active i j s x → D.T i j s x < D.C c →
    E.T i j s x = L (D.T i j s x) ∧ E.R i j s x = D.R i j s x
  reflect : ∀ ⦃i j s x⦄, i < r → E.active i j s x → E.T i j s x < E.C c →
    D.T i j s x < D.C c
  mixed : ∀ ⦃i j s x y⦄, i < r → D.active i j s x → x < u → c ≤ s j →
    Joined (n+(u-c)) (fire M c u k H) i s x (old c u y) →
    PTO.Path G (Row.bump (D.R i j s x) (degree j)) (L (D.T i j s x)) (E.C y)
  exact_left : ∀ ⦃i x y⦄ ⦃s : Word K⦄, i < r → x < y → y < u → M i x y = ↑s →
    ∀ l : Fin K, l.val+1 = K → PTO.Path G (D.beta i s x l) (C x) (C y)
  exact_cross : ∀ ⦃i x y⦄ ⦃s : Word K⦄, i < r → c ≤ x → x < u → c ≤ y → y < n →
    fire M c u k H i x (old c u y) = ↑s → ∀ l : Fin K, l.val+1 = K →
      PTO.Path G (D.beta i s x l) (C x) (E.C y)

namespace Bridge
variable {D : Ledger F r n M} {E : Ledger G r n M} (p : Bridge D E k c u H)
  {a b' : Fin G.width} {v w : Row}

def Side (i : Nat) (j : Fin K) (s : Word K) (x : Nat) (a : Fin G.width) (v : Row) :=
  (x < u ∧ D.active i j s x ∧ a = p.L (D.T i j s x) ∧ v = D.R i j s x) ∨
  ∃ y t, x = old c u y ∧ s = Word.shift c u t ∧ E.active i j t y ∧
    a = E.T i j t y ∧ v = E.R i j t y

def From (i : Nat) (j : Fin K) (s : Word K) (x : Nat) (a : Fin G.width) (v : Row) :=
  ∃ y, Joined (n+(u-c)) (fire M c u k H) i s x y ∧ p.Side i j s y a v

theorem source (ir : i < r) (ticket : Ticket (n+(u-c)) (fire M c u k H) i j s x) :
    ∃ a v, p.From i j s x a v := by
  obtain ⟨w,y,t,wy,yn,e,rfl,g⟩ := ticket
  rcases p.pay.layout ir wy yn e with ⟨yu,m⟩|⟨w,y,q,lt,bn,rfl,rfl,rfl,m⟩|⟨y,cw,wu,cy,h,rfl⟩
  · exact ⟨_,_,w,g,.inl ⟨wy.trans yu,D.live_exact ir wy (yu.trans p.pay.un) m j,rfl,rfl⟩⟩
  · exact ⟨_,_,_,g,.inr ⟨w,Word.head j q,rfl,rfl,E.live_exact ir lt bn m j,rfl,rfl⟩⟩
  · exact ⟨_,_,_,g,.inl ⟨wu,p.prepared ir cw wu cy h e j,rfl,rfl⟩⟩

theorem fixed_mixed (ir : i < r) (xu : x < u) (a : D.active i j s x)
    (e : Joined (n+(u-c)) (fire M c u k H) i (Word.shift c u s) x (old c u y)) :
    E.active i j s y ∧ E.T i j s y = p.L (D.T i j s x) ∧ E.R i j s y = D.R i j s x := by
  have frozen (m) : s m < c := by
    by_contra! no
    have f : old c u (s m) ≤ x := e.symm.fits.2 m
    rw [old_ge no] at f
    omega
  rw [show Word.shift c u s = s from funext fun m => old_lt (frozen m)] at e
  obtain ⟨g,z,zc,t⟩ := p.pay.mixed_frozen ir xu frozen e
  have lt : D.T i j s x < D.C c := by
    rcases lt_or_eq_of_le zc with l|rfl
    · obtain ⟨b,q,_⟩ := D.coherent ir a t
      rw [q]
      exact (Clean.upper p.nf ir b).trans_lt (D.pos l (p.pay.cu.trans p.pay.un))
    · exact p.clean.toClean.earlier p.nf ir a t (frozen j)
  obtain ⟨b,q,w⟩ := E.coherent ir (by rw [p.active]; exact a : E.active i j s x) g
  obtain ⟨r,l⟩ := p.fixed ir a lt
  exact ⟨b,q.symm.trans r,w.symm.trans l⟩

end Bridge
end Ledger
end
end OmegaY.PTO.Table
#print axioms OmegaY.PTO.Table.Ledger.Bridge.source

