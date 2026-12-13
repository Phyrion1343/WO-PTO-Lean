import OneYTruth.OmegaPTO.HelperPrefix
import OneYTruth.OmegaPTO.TableSame

namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion Helpers
open Expansion.Dynamics (GeneratedExpr Desc)
noncomputable section

variable {A B : Mountain} {L K r n x y i : Nat} {M : Table K}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {D : Ledger (Frame.ofMountain A) r n M} {t : Fin (Frame.ofMountain A).width} {u : Fin (Frame.ofMountain B).width}

theorem Tracks.rebase (s : Tracks D t x) (nf : (F).Normal) (ng : (G).Normal)
    (sh : Shared A B L) (k : MountainKeyDimension A K) (size : L ≤ (G).width)
    (tail : t.val ≤ L) (yn : y < n)
    (send : ∀ ⦃a⦄, s.field a → ∃ b : Fin (G).width, b.val = a.val ∧ PTO.Path G Public.first b u)
    (mark : ∀ ⦃i⦄, i ≤ y → ∃ b : Fin (G).width, b.val = (D.C i).val ∧ PTO.Path G Public.second b u) :
    ∃ (E : Ledger G r n M) (p : Tracks E u y), ∀ e : y = x, s.Same (e ▸ p) := by
  let w := sh.addr nf ng size u k
  have inside {a} (h : s.field a) : a.val < L := lt_of_lt_of_le (s.before nf h) tail
  have fits : D.FitsIn L := fun {_} hi => inside (s.semantic hi)
  let E := s.disc.toClean.push w fits s.disc.nest
  have val {a} (h : s.field a) : (w.col a).val = a.val := sh.addr_val nf ng size u k (inside h)
  have disc : E.Disciplined :=
    ⟨s.disc.toClean.push_clean w fits s.disc.nest,
      s.disc.toClean.push_nested w fits s.disc.nest,
      s.disc.toClean.push_labels w fits s.disc.nest s.disc.labels⟩
  let field (b : Fin (G).width) := ∃ a, s.field a ∧ b = w.col a
  have trace {i b} (h : E.Uses i b) : ∃ a, D.Uses i a ∧ b = w.col a := by
    rcases h with ⟨hi,e|⟨i',j,v,a,ir,f,g,h'⟩⟩
    · exact ⟨_,⟨hi,.inl rfl⟩,e⟩
    · exact ⟨_,⟨hi,.inr ⟨i',j,v,a,ir,f,g,rfl⟩⟩,h'.symm⟩
  have back {a b} (f : s.field a) (g : s.field b) (l : w.col a < w.col b) : a < b :=
    (val f).symm.trans_lt (lt_of_lt_of_eq l (val g))
  have route {a b α} (f : s.field a) (g : s.field b) (p : PTO.Path F α a b) :
      PTO.Path G α (w.col a) (w.col b) := sh.route nf ng (inside g) (val f) (val g) p
  have seen {a} (h : s.field a) : field (w.col a) := ⟨a,h,rfl⟩
  refine ⟨E,⟨s.positive,disc,yn,field,s.gear,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact ⟨w.last (fits hi) (s.technical hi).last,(s.technical hi).low⟩
  · rintro _ ⟨a,h,rfl⟩
    exact w.occurs (inside h) (s.short h)
  · rintro _ _ ⟨a,f,rfl⟩ ⟨b,g,rfl⟩ l
    exact route f g (s.pair f g (back f g l))
  · rintro i _ h ⟨b,g,rfl⟩ l
    exact route (s.semantic h) g (s.full h g (back (s.semantic h) g l))
  · rintro _ ⟨a,f,rfl⟩
    obtain ⟨b,e,p⟩ := send f
    rwa [Fin.ext (e.trans (val f).symm)] at p
  · intro i hi
    obtain ⟨b,e,p⟩ := mark hi
    rw [Fin.ext (e.trans (val (s.semantic (hi.trans_lt yn))).symm)] at p
    exact p
  · intro i b h
    obtain ⟨a,f,rfl⟩ := trace h
    exact seen (s.head f)
  · intro i b h
    obtain ⟨a,f,rfl⟩ := trace h
    obtain ⟨v,X,Y,p,hv,hX,hY,order⟩ := s.pack f
    have ha := s.head f
    refine ⟨_,_,_,⟨?_,w.mono p.before (inside hX),route ha hX p.left,route ha hY p.right,
      route hX hY p.tag⟩,seen hv,seen hX,seen hY,?_⟩
    · rw [val hv,val ha,p.next]
    · intro j b g l
      obtain ⟨a',f',rfl⟩ := trace g
      exact w.mono (order f' (back ha (s.head f') l)) (inside (s.head f'))
  · rintro rfl
    refine ⟨rfl,fun {_} h => val (s.semantic h),?_,fun {_} _ => rfl,
      fun {_} h => ⟨_,seen h,val h⟩⟩
    intro i j v a ir h
    exact sh.addr_val nf ng size u k (s.disc.toClean.head_bound w fits ir h)

end
end OmegaY.PTO.Table.Ledger
