import OneYTruth.OmegaPTO.TableCombine

/-!
# One executable semantic payment preserves all table invariants

The left semantic positions are literal. The remaining ones come
from re-reading the right copy. Every head used by the result is
traced back to a head with the appropriate label on one of the two
branches.
-/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

variable {F G : Frame} {K r n i k x y c u L : Nat} {M : Table K}
  {s t H : Word K} {j l b : Fin K}

namespace Disciplined
variable {D : Ledger F r n M} (d : D.Disciplined) (w : Readdress F G K L)
    (bound : D.FitsIn L)

theorem push : (d.toClean.push w bound d.nest).Disciplined :=
  ⟨d.toClean.push_clean w bound d.nest,d.toClean.push_nested w bound d.nest,
    d.toClean.push_labels w bound d.nest d.labels⟩

theorem push_uses {a : Fin G.width} (e : (d.toClean.push w bound d.nest).Uses x a) :
    ∃ z, D.Uses x z ∧ a = w.col z := by
  rcases e with ⟨xn,rfl|⟨i,j,s,y,ir,q,rfl,rfl⟩⟩
  · exact ⟨D.C x,⟨xn,.inl rfl⟩,rfl⟩
  · exact ⟨D.T i j s y,⟨xn,.inr ⟨i,j,s,y,ir,q,rfl,rfl⟩⟩,rfl⟩

end Disciplined

namespace PaymentStep

variable {front : List Nat} {last : Nat} {A : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D : Ledger (Frame.ofMountain A) r n M}
  (pay : Payment r n M c u k H) (lastKey : b.val+1 = K)
  (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
  (d : D.Disciplined) (ready : D.Prepared k c u H) (f : D.FitsIn front.length)
  (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K)
local notation "F₀" => Frame.ofMountain A
local notation "G₀" => Frame.ofMountain step.B
local notation "w" => step.readdress ev dim
local notation "E₀" => d.toClean.push (w) f d.nest

def left (a : Fin (F₀).width) : Fin (G₀).width :=
  if h : a.val < step.j.val then ⟨a.val,h.trans step.j.isLt⟩ else step.j

include f pay in
theorem low {a : Fin (F₀).width} (lt : a < D.C u) :
    a.val < step.j.val := by
  rw [step.boundary]
  exact lt_trans lt (f pay.un)

include f pay in
theorem place {a : Fin (F₀).width} (lt : a < D.C u) :
    (left step a).val = a.val := by rw [left,dif_pos (low pay step f lt)]

def column (x : Nat) : Fin (G₀).width :=
  if x < u then left step (D.C x) else step.rightCol (D.C (x-(u-c)))

theorem col_left (xu : x < u) : column step x = left step (D.C x) := if_pos xu

include f pay in
theorem fixed {a : Fin (F₀).width} (lt : a < D.C c) :
    step.rightCol a = left step a := by
  apply Fin.ext
  rw [step.col_val (lt_trans lt step.cut_lt),old_lt (show a.val < _ from lt),
    place pay step f (lt.trans (D.pos pay.cu pay.un))]

include f pay in
theorem col_right (x : Nat) : column step (old c u x) = step.rightCol (D.C x) := by
  rcases lt_or_ge x c with l|l
  · rw [old_lt l,col_left step (l.trans pay.cu),fixed pay step f (D.pos l (pay.cu.trans pay.un))]
  rw [old_ge l,column,if_neg (by omega : ¬ x+(u-c)<u),Nat.add_sub_cancel]

include f pay in
theorem pos (xy : x < y) (yn : y < n+(u-c)) : column step x < column step y := by
  by_cases yu : y < u
  · rw [col_left step (xy.trans yu),col_left step yu]
    change (left step _).val < (left step _).val
    rw [place pay step f (D.pos (xy.trans yu) pay.un),place pay step f (D.pos yu pay.un)]
    exact D.pos xy (yu.trans pay.un)
  obtain ⟨z,cz,zn,rfl⟩ := tail_old pay.cu (le_of_not_gt yu) yn
  rw [col_right pay step f]
  by_cases xu : x < u
  · rw [col_left step xu]
    have lt : left step (D.C x) < step.j := by
      change (left step _).val < step.j.val
      rw [place pay step f (D.pos xu pay.un)]
      exact low pay step f (D.pos xu pay.un)
    rcases lt_or_eq_of_le cz with l|rfl
    · rw [← step.mapped_cut] at lt
      exact lt.trans (step.right_mono (D.pos l zn) (f zn))
    · rw [step.mapped_cut]; exact lt
  obtain ⟨a,_,_,rfl⟩ := tail_old pay.cu (le_of_not_gt xu) (xy.trans yn)
  rw [col_right pay step f]
  exact step.right_mono (D.pos ((old_strict c u).lt_iff_lt.mp xy) zn) (f zn)

include f pay in
theorem path {a b' : Fin (F₀).width} {α : Row} (lt : b' < D.C u)
    (p : PTO.Path F₀ α a b') : PTO.Path G₀ α (left step a) (left step b') := by
  obtain ⟨x,y,ex,ey,v⟩ := step.frozen p (lt_trans lt (f pay.un))
  have al := (p.lt (build_normal_of_success ha).toOrdered).trans lt
  rwa [Fin.ext ((place pay step f al).trans ex.symm),Fin.ext ((place pay step f lt).trans ey.symm)]

include f pay in
theorem literal {a b' : Fin (F₀).width} {m : Nat} {α : Row} (lt : b' < D.C u)
    (p : Covers F₀ m α a b') : Covers G₀ m α (left step a) (left step b') := by
  have al : a < D.C u := lt_of_le_of_lt
    (p.leg.elim Eq.le fun q => (q.lt (build_normal_of_success ha).toOrdered).le) lt
  exact ⟨step.shared.peak (low pay step f al) (place pay step f al) p.peak,
    p.leg.imp (congrArg (left step)) (path pay step f lt)⟩

include pay lastKey ready in
def bridge : Bridge D (E₀) k c u H where
  pay := pay
  clean := d
  prepared := ready
  target := d.push (w) f
  nf := build_normal_of_success ha
  ng := build_normal_of_success step.run
  C := column step
  pos := fun {_ _} => pos pay step f
  L := left step
  left := fun {_} => col_left step
  right := fun {_} _ => col_right pay step f _
  place := fun {_} => place pay step f
  fence := by
    intro a l
    change left step a < step.rightCol (D.C c)
    rw [step.mapped_cut]
    change (left step a).val < step.j.val
    rw [place pay step f l]
    exact low pay step f l
  literal := fun {_ _ _ _} => literal pay step f
  seen := by
    intro i x ir xu
    obtain ⟨a,g,h⟩ := d.band ir (xu.trans pay.un)
    obtain ⟨v',q,m,e⟩ := step.shared.occurs (low pay step f (D.pos xu pay.un)) g
    rw [col_left step xu]
    exact ⟨a,⟨_,Fin.ext (q.trans (place pay step f (D.pos xu pay.un)).symm),m,e⟩,h⟩
  active := rfl
  fixed := by
    intro i j s x ir a lt
    exact ⟨fixed pay step f lt,(w).report_fixed (x:=D.T i j s x)
      (fun _ o => step.fixed lt o) _ _⟩
  reflect := by
    intro i j s x ir a lt
    change step.rightCol (D.T i j s x) < step.rightCol (D.C c) at lt
    rcases lt_trichotomy (D.T i j s x) (D.C c) with e|q|l
    · exact e
    · exact (lt.ne (congrArg step.rightCol q)).elim
    · exact (lt.not_gt (step.right_mono l (d.toClean.head_bound (w) f ir a))).elim
  mixed := by
    intro i j s x y ir a xu new e
    have fd := d.toClean.push_fixed (w) f d.nest c (fun _ l _ o => step.fixed l o)
    obtain ⟨z,q,h⟩ := short_mixed pay lastKey step d.toClean ir fd (d.push (w) f).own
      step.mapped_cut.symm a xu new e
    have lt := (Clean.upper (build_normal_of_success ha) ir a).trans_lt (D.pos xu pay.un)
    rwa [Fin.ext ((place pay step f lt).trans q.symm)]
  exact_left := by
    intro i x y s ir xy yu m l hl
    rw [col_left step (xy.trans yu),col_left step yu]
    exact path pay step f (D.pos yu pay.un) (D.exact_path ir xy (yu.trans pay.un) m _ hl)
  exact_cross := by
    intro i x y s ir cx xu cy yn m l hl
    have eq : l = b := by omega
    subst l
    have fd := d.toClean.push_fixed (w) f d.nest c (fun _ h _ o => step.fixed h o)
    obtain ⟨z,q,h⟩ := seam pay lastKey step fd (d.push (w) f).own step.mapped_cut.symm
      ir cx xu cy yn m (ready ir cx xu cy yn m)
    rwa [col_left step xu,Fin.ext ((place pay step f (D.pos xu pay.un)).trans q.symm)]

end PaymentStep
end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.PaymentStep.bridge

