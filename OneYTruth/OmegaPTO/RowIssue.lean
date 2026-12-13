import OneYTruth.OmegaPTO.RowLocal

/-! Installing the exceptional foreign head. All existing packages
retain their right-hand occupants. The newly issued package is wholly
inside the gap before the transported old head. -/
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

namespace Safe
variable {q : RowStep v ha (U K r) c m}

theorem issue (z : Safe s q) (g : D.Uses i c) (cp : D.C j < c)
    (paid : Bundle F (U K r) (Row.bump (s.gear j) 0) c f X Y)
    (hf : s.field f) (hx : s.field X) (hy : s.field Y) (l : Y < m)
    {E : Ledger (Frame.ofMountain q.B) r n M} (disc : E.Disciplined)
    (col : ∀ i, E.C i = q.rightCol (D.C i))
    (used : ∀ ⦃i a⦄, E.Uses i a → (i = j ∧ a.val = c.val) ∨
      ∃ t, D.Uses i t ∧ a = q.rightCol t) :
    Nonempty (Tracks E (q.rightCol t) x) := by
  have nf := build_normal_of_success ha
  have xy := paid.tag.lt nf.toOrdered
  have cy := paid.right.lt nf.toOrdered
  have xl : X < m := xy.trans l
  have cm := cy.trans l
  have fm := paid.before.trans xl
  refine ⟨⟨s.positive,disc,s.mark,Kept s q,(fun i => q.rightRow (D.C i) (s.gear i)),?_,
    fun {_} => z.short,fun {_ _} => z.pair,?_,fun {_} => z.sent,?_,?_,?_⟩⟩
  · intro i h'; rw [col]; exact z.technical h'
  · intro i a h' u; rw [col]; exact z.full h' u
  · intro i h'; rw [col]; exact z.marked h'
  · intro i' a' w
    rcases used w with ⟨_,e⟩|⟨b,r,rfl⟩
    · exact ⟨_,z.root,.inr ⟨cm,e⟩⟩
    · exact ⟨_,s.head r,.inl rfl⟩
  · intro i' a' w
    rcases used w with ⟨rfl,e⟩|⟨b,r,rfl⟩
    · rw [q.fixed cp (s.technical w.1).last.occurs]
      obtain ⟨a₀,f',X',Y',ea,ef,ex,ey,p',low⟩ := paid.third q (z.lim hy)
      refine ⟨_,_,_,(show a₀ = a' from Fin.ext (ea.trans e.symm)) ▸ p',
        ⟨f,hf,.inr ⟨fm,ef⟩⟩,⟨X,hx,.inr ⟨xl,ex⟩⟩,⟨Y,hy,.inr ⟨l,ey⟩⟩,?_⟩
      intro k b w' lt
      rcases used w' with ⟨_,eq⟩|⟨v',u',rfl⟩
      · exact (lt.ne (Fin.ext (e.trans eq.symm))).elim
      rcases lt_or_ge v' c with vc|vc
      · have bad := z.early vc
        rw [Fin.lt_def,bad,e] at lt
        exact (lt_asymm lt vc).elim
      · exact Nat.lt_of_lt_of_le (show Y'.val < front.length from
          (show Y'.val < q.j.val from low).trans_eq q.boundary) (z.late (s.head u') vc)
    · obtain ⟨_,_,_,u',hf',hx',hy',later,earlier⟩ := z.right_pack r
      refine ⟨_,_,_,u',hf',hx',hy',?_⟩
      intro k d v' lt
      rcases used v' with ⟨_,ed⟩|⟨_,w',rfl⟩
      · have bc : b < c := by
          by_contra! cb
          have := z.late (s.head r) cb
          exact ((ed.trans_lt q.cut_lt).not_ge (le_trans this lt.le)).elim
        rw [Fin.lt_def,ed]
        exact earlier g bc le_rfl
      · exact later w' lt

end Safe
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Safe.issue

