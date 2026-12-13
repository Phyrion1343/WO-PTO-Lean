import OneYTruth.OmegaPTO.ZeroNativeWindow
import OneYTruth.OmegaPTO.HelperTrim

/-! Consume the last helper by truncating the actual generated word.
All earlier roles and earlier helpers remain in the shared prefix. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}

structure Slice (s : Stage 0 r) (x : Nat) (v : GeneratedExpr) (N : Nat) where
  word : GeneratedExpr
  prior : Dynamics.Path v.val word.val
  front : List Nat
  last : Nat
  A : Mountain
  eq : word.val.val = front ++ [last]
  ha : build (front ++ [last]) = .ok A
  D : Board (Frame.ofMountain A) s x
  R : Reserve (Frame.ofMountain A) D.t (N+1)
  stop : (R.atCol (Fin.last N)).val = front.length

theorem Loaded.slice (p : Loaded s x v (N+1)) : Nonempty (Slice s x v N) := by
  obtain ⟨A,D,h,⟨R⟩⟩ := p
  obtain ⟨w,B,f,l,path,e,build,q,u⟩ := trim (s:=v) h (R.atCol (Fin.last N))
  let nf := build_normal_of_success h
  let ng := build_normal_of_success build
  obtain ⟨k,ck⟩ := last_col build
  obtain ⟨E,et,_⟩ := Window.transfer nf ng D q (ck.trans u)
    ((R.after (Fin.last N)).lt nf.toOrdered).le
  obtain ⟨S,cs⟩ := Window.reserve nf ng R q et
  exact ⟨⟨w,path,f,l,B,e,build,E,S,cs.trans u.symm⟩⟩

namespace Slice
variable (z : Slice s x v N)

theorem terminal_lt : z.D.t.val < z.front.length :=
  (show z.D.t.val < (z.R.atCol (Fin.last N)).val from
    (z.R.after _).lt (build_normal_of_success z.ha).toOrdered).trans_eq z.stop

theorem lt {a} (l : a < s.n) : (z.D.C a).val < z.front.length :=
  lt_trans ((z.D.terminal l).lt (build_normal_of_success z.ha).toOrdered) z.terminal_lt

theorem earlier {a} (l : a < s.n) :
    Path (Frame.ofMountain z.A) floorRow (z.D.C a) (z.R.atCol (Fin.last N)) :=
  (z.D.terminal l).trans (z.R.after _)

theorem remaining (i : Fin N) :
    (z.R.atCol i.castSucc).val < z.front.length :=
  (show (z.R.atCol i.castSucc).val < (z.R.atCol (Fin.last N)).val from
    (z.R.line (Fin.castSucc_lt_last i)).lt (build_normal_of_success z.ha).toOrdered).trans_eq z.stop

theorem pay (d : s.Move) :
    Nonempty (RowStep z.word.val z.ha (layer d.i) (z.D.C d.c) (z.D.C d.u)) :=
  row_step z.word.property z.eq z.ha z.stop (z.D.link d.ok.2.2.2) (z.earlier d.un)

theorem reset :
    Nonempty (RowStep z.word.val z.ha secondRow (z.D.C (s.pos x)) z.D.t) :=
  row_step z.word.property z.eq z.ha z.stop (z.D.short le_rfl) (z.R.after _)

variable {β : Row} {c u : Fin (Frame.ofMountain z.A).width}
    (p : RowStep z.word.val z.ha β c u)

noncomputable def output : GeneratedExpr := ⟨_,p.standard⟩

theorem strict : Desc (output z p).val v.val := by
  rcases z.prior.eq_or_desc with e|e
  · exact e ▸ p.copied
  · exact p.copied.trans e

def reserve : Reserve (Frame.ofMountain p.B) (p.rightCol z.D.t) N where
  atCol i := p.rightCol (z.R.atCol i.castSucc)
  after i := p.right_bottom (z.remaining i) (z.R.after i.castSucc)
  line {i j} l := p.right_bottom (z.remaining j) (z.R.line (show i.castSucc < j.castSucc from l))

end Slice
end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Loaded.slice
#print axioms OmegaY.PTO.Zero.Native.Slice.reserve
