import OneYTruth.OmegaPTO.HelperTail
import OneYTruth.OmegaPTO.HelperRebase

namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion Helpers
open Expansion.Dynamics (GeneratedExpr Desc)
noncomputable section

variable {A B : Mountain} {L K r n x y i : Nat} {M : Table K}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {D : Ledger (Frame.ofMountain A) r n M} {t : Fin (Frame.ofMountain A).width} {u : Fin (Frame.ofMountain B).width}

theorem Tracks.keep (s : Tracks D t x) (nf : (F).Normal) (ng : (G).Normal)
    (sh : Shared A B L) (k : MountainKeyDimension A K) (size : L ≤ (G).width)
    (tail : t.val < L) (eq : u.val = t.val) :
    ∃ (E : Ledger G r n M) (p : Tracks E u x), s.Same p := by
  have send {a β} (d : PTO.Path F β a t) :
      ∃ b : Fin (G).width, b.val = a.val ∧ PTO.Path G β b u := by
    obtain ⟨b,v,cb,cv,g⟩ := sh.path nf ng d tail
    exact ⟨b,cb,Fin.ext (cv.trans eq.symm) ▸ g⟩
  obtain ⟨E,p,h⟩ := s.rebase nf ng sh k size tail.le s.mark
    (fun {_} f => send (s.sent f)) (fun {_} hi => send (s.marked hi))
  exact ⟨E,p,h rfl⟩

variable {v : GeneratedExpr} {N : Nat}

structure Work (K r n : Nat) (M : Table K) (x N : Nat) (v : GeneratedExpr) where
  A : Mountain
  run : build v.val.val = .ok A
  dim : MountainKeyDimension A K
  D : Ledger (Frame.ofMountain A) r n M
  t : Fin (Frame.ofMountain A).width
  tracks : Tracks D t x
  reserve : Reserve (Frame.ofMountain A) t N

structure Window (K r n : Nat) (M : Table K) (x N : Nat) (v : GeneratedExpr) where
  front : List Nat
  last : Nat
  A : Mountain
  word : v.val.val = front ++ [last]
  run : build (front ++ [last]) = .ok A
  dim : MountainKeyDimension A K
  D : Ledger (Frame.ofMountain A) r n M
  t : Fin (Frame.ofMountain A).width
  tracks : Tracks D t x
  tail : Tail (Frame.ofMountain A) t N front.length

theorem Work.window (s : Work K r n M x (N+1) v) :
    ∃ (w : GeneratedExpr) (p : Window K r n M x N w),
      Dynamics.Path v.val w.val ∧ s.tracks.Same p.tracks ∧ Shared s.A p.A (s.t.val+1) := by
  let j := s.reserve.atCol (Fin.last N)
  obtain ⟨w,B,f,l,path,e,hb,sh,len⟩ := trim s.run j
  let nf := build_normal_of_success s.run
  let ng := build_normal_of_success hb
  have size : j.val+1 ≤ (Frame.ofMountain B).width := by
    change j.val+1 ≤ B.size
    rw [build_size hb]
    simp [len]
  have tl : s.t.val < j.val := (s.reserve.after (Fin.last N)).lt nf.toOrdered
  have sh' : Shared s.A B (f.length+1) := len.symm ▸ sh
  obtain ⟨u,cu,⟨a⟩⟩ := s.reserve.window nf ng sh' len.symm
  obtain ⟨E,p,h⟩ := s.tracks.keep nf ng sh s.dim size (Nat.lt_succ_of_lt tl) cu
  have hb' : build w.val.val = .ok B := by rw [e,hb]
  exact ⟨w,⟨f,l,B,e,hb,path_dim path s.run hb' s.dim,E,u,p,a⟩,path,h,fun _ l => sh _ (by omega)⟩

theorem Window.cut (s : Window K r n M x N v)
    {a b : Fin (Frame.ofMountain s.A).width} {β : Row}
    (f : s.tracks.field b) (p : PTO.Path (Frame.ofMountain s.A) β a b) :
    Nonempty (RowStep v.val s.run β a b) :=
  row_step v.property s.word s.run s.tail.endcol p ((s.tracks.sent f).trans s.tail.edge)

def Window.next (s : Window K r n M x N v)
    {a b : Fin (Frame.ofMountain s.A).width} {β : Row}
    (cut : RowStep v.val s.run β a b)
    {m z : Nat} {P : Table K} {E : Ledger (Frame.ofMountain cut.B) r m P}
    (p : Tracks E (cut.rightCol s.t) z) :
    Work K r m P z N ⟨_,cut.standard⟩ :=
  ⟨cut.B,cut.run,cut.right_dim s.word s.dim,E,_,p,Classical.choice (s.tail.right cut)⟩

end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.Work.window
