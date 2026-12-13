import OneYTruth.OmegaPTO.RowFields
import OneYTruth.OmegaPTO.TableReceiptStep
import OneYTruth.OmegaPTO.HelperSupply

namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (GeneratedExpr)
noncomputable section

variable {A B : Mountain} {L K : Nat}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)

theorem path_dim {s v : Dynamics.Expr} (p : Dynamics.Path s v)
    (a : build s.val = .ok A) (b : build v.val = .ok B) (h : MountainKeyDimension A K) :
    MountainKeyDimension B K := by
  have e := Except.ok.inj (a.symm.trans (Dynamics.diagram_build s))
  have f := Except.ok.inj (b.symm.trans (Dynamics.diagram_build v))
  subst A B
  exact p.key_dimension h

theorem Shared.route (sh : Shared A B L) (n : (F).Normal) (m : (G).Normal)
    {a b : Fin (F).width} {x y : Fin (G).width} {α : Row}
    (h : b.val < L) (ca : x.val = a.val) (cb : y.val = b.val)
    (p : Path F α a b) : Path G α x y := by
  obtain ⟨u,v,e,f,d⟩ := sh.path n m p h
  rwa [Fin.ext (e.trans ca.symm),Fin.ext (f.trans cb.symm)] at d

def Shared.addr (sh : Shared A B L) (n : (F).Normal) (m : (G).Normal)
    (size : L ≤ (G).width) (t : Fin (G).width) (k : MountainKeyDimension A K) :
    Readdress F G K L := by
  let col (a : Fin (F).width) : Fin (G).width := if h : a.val < L then ⟨_,h.trans_le size⟩ else t
  have eq {a : Fin (F).width} (l : a.val < L) : (col a).val = a.val := by simp [col,l]
  refine ⟨n,m,col,fun _ a => a,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro a b lt l
    exact ((eq (lt_trans lt l)).trans_lt lt).trans_eq (eq l).symm
  · intro a α l o
    obtain ⟨u,c,r,e⟩ := sh.occurs l o
    exact ⟨u,Fin.ext (c.trans (eq l).symm),r,e⟩
  · rintro _ _ _ ⟨u,_,_,rfl⟩ i hi
    exact k u i hi
  · intro a α d l o
    obtain ⟨u,c,r,e⟩ := sh.occurs l o.occurs
    exact ⟨u,Fin.ext (c.trans (eq l).symm),e,sh.below n.toOrdered m.toOrdered l o c r e⟩
  · intro a b α β d l _ _ e p
    exact ⟨e,sh.route n m l (eq (lt_trans (p.lt n.toOrdered) l)) (eq l) p⟩

theorem Shared.addr_val (sh : Shared A B L) (n : (F).Normal) (m : (G).Normal)
    (size : L ≤ (G).width) (t : Fin (G).width) (k : MountainKeyDimension A K)
    {a : Fin (F).width} (l : a.val < L) :
    ((sh.addr n m size t k).col a).val = a.val := by simp [addr,l]

end
end OmegaY.PTO
