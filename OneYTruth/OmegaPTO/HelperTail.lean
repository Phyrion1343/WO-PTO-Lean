import OneYTruth.OmegaPTO.HelperPrefix

namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (GeneratedExpr)
noncomputable section

variable {A B : Mountain} {N : Nat}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {t : Fin (Frame.ofMountain A).width}

structure Tail (J : Frame) (u : Fin J.width) (N L : Nat) extends Reserve J u N where
  j : Fin J.width
  endcol : j.val = L
  edge : Path J floorRow u j
  margin : ∀ i, (atCol i).val < L

theorem Tail.lt {J : Frame} {u : Fin J.width} {L : Nat}
    (h : Tail J u N L) (nf : J.Normal) : u.val < L :=
  (show u.val < h.j.val from h.edge.lt nf.toOrdered).trans_eq h.endcol

theorem Reserve.window (h : Reserve F t (N+1)) {L : Nat}
    (nf : (F).Normal) (ng : (G).Normal) (sh : Shared A B (L+1))
    (last : (h.atCol (Fin.last N)).val = L) :
    ∃ u : Fin (G).width, u.val = t.val ∧ Nonempty (Tail G u N L) := by
  have path := h.after (Fin.last N)
  obtain ⟨u,j,cu,cj,e⟩ := sh.path nf ng path (by omega)
  have endcol := cj.trans last
  have bound (i : Fin N) : (h.atCol i.castSucc).val < L :=
    (show (h.atCol i.castSucc).val < (h.atCol (Fin.last N)).val from
      (h.line (Fin.castSucc_lt_last i)).lt nf.toOrdered).trans_eq last
  let v (i : Fin N) : Fin (G).width :=
    ⟨_,(bound i).trans (endcol.symm.trans_lt j.isLt)⟩
  refine ⟨u,cu,⟨⟨⟨v,?_,?_⟩,j,endcol,e,bound⟩⟩⟩
  · exact fun i => sh.route nf ng (Nat.lt_succ_of_lt (bound i)) cu rfl (h.after i.castSucc)
  · intro i k l
    exact sh.route nf ng (Nat.lt_succ_of_lt (bound k)) rfl rfl
      (h.line (show i.castSucc < k.castSucc from l))

theorem Tail.right {front : List Nat} {last : Nat} {v : Dynamics.Expr}
    {ha : build (front ++ [last]) = .ok A} {a b : Fin (Frame.ofMountain A).width}
    {β : Row} (h : Tail F t N front.length) (s : RowStep v ha β a b) :
    Nonempty (Reserve (Frame.ofMountain s.B) (s.rightCol t) N) :=
  ⟨⟨fun i => s.rightCol (h.atCol i),fun i => s.right_bottom (h.margin i) (h.after i),
    fun {_ j} lt => s.right_bottom (h.margin j) (h.line lt)⟩⟩

end
end OmegaY.PTO.Helpers

