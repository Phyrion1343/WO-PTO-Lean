import OneYTruth.Gap.GOneGridCore
import OneYTruth.Gap.HullTriangle
import OneYTruth.Gap.NameWide

/-!
# A bounded one-coordinate clock for old endpoints

For a right endpoint b < a and a band m, replace SELF by b and
put the resulting digit y < b+1 in the triangular row ωb + m.
An entire internally finite collection of bands at all low endpoints
therefore fits into one grid row.
-/
namespace OmegaY.PTO.Gap.Thin.GOne
open Function Reduct RowRec BoundedDef HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section

def strip (b : O H) (m : Num V) := add H (split H b (zNum H)) (HeadClock.cast H m)

theorem strip_grows (b : O H) (m : Num V) : b ≤ strip b m :=
  (split_grows H b _).trans (grows H _ _)

theorem strip_lt {b c : O H} {m r : Num V}
    (p : b < c ∨ b = c ∧ number H m < number H r) : strip b m < strip c r := by
  rcases p with h|⟨rfl,h⟩
  · exact (add_under (split_lt H (.inl h)) (fun _ => split_limit H) _).trans_le (grows H _ _)
  exact HeadClock.strict H _ (show HeadClock.cast H m < HeadClock.cast H r from h)

def Low (b : O H) (m : Num V) (d x : Axis H) :=
  ∃ y : O H, ((d < b.val ∧ d = y.val) ∨ (d = a H ∧ b = y)) ∧
    (HullTriangle.rank (strip b m) y).val = x

theorem low_exists {b : O H} (m : Num V) {d : Axis H} (p : d < b.val ∨ d = a H) :
    ∃ x, Low b m d x := by
  rcases p with p|p
  · exact ⟨_,⟨d,p.trans b.property⟩,.inl ⟨p,rfl⟩,rfl⟩
  exact ⟨_,b,.inr ⟨p,rfl⟩,rfl⟩

theorem Low.unique {b : O H} {m : Num V} {d : Axis H}
    (p : Low b m d x) (q : Low b m d y) : x = y := by
  obtain ⟨i,s,rfl⟩ := p
  obtain ⟨j,t,rfl⟩ := q
  have e : i = j := by
    rcases s with ⟨h,rfl⟩|⟨rfl,rfl⟩ <;> rcases t with ⟨g,e⟩|⟨g,e⟩
    · exact Subtype.ext e
    · exact ((h.trans b.property).ne g).elim
    · exact (b.property.asymm g).elim
    · exact e
  rw [e]

theorem Low.lt {b c : O H} {m r : Num V} {d e : Axis H}
    (p : Low b m d x) (q : Low c r e y)
    (lt : b < c ∨ b = c ∧ (number H m < number H r ∨ m = r ∧ d < e)) : x < y := by
  obtain ⟨i,s,rfl⟩ := p
  obtain ⟨j,t,rfl⟩ := q
  have lo : i ≤ b := by
    rcases s with ⟨h,rfl⟩|⟨_,rfl⟩
    · exact le_of_lt (show i < b from h)
    exact le_rfl
  refine HullTriangle.rank_lt (lo.trans (strip_grows b m)) ?_
  rcases lt with h|⟨rfl,h|⟨rfl,h⟩⟩
  · exact .inl (strip_lt (.inl h))
  · exact .inl (strip_lt (.inr ⟨rfl,h⟩))
  refine .inr ⟨rfl,?_⟩
  rcases s with ⟨k,rfl⟩|⟨rfl,_⟩
  · rcases t with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact h
    exact k
  exact ((le_height H e).not_gt h).elim

def Place (l : Num V) (s : Idx H) (u : Num V) (x : Axis H) :=
  ∃ m : Num V, s.digits 0 = number H m ∧
    ((∃ b : O H, s.target = b.val ∧ u = l ∧ Low b m (s.digits 1) x) ∨
     (s.target = a H ∧ u = offset H (bump H l) m ∧ x = s.digits 1))

def stop (H : HeadData V) (l n : Num V) := bump H (offset H (bump H l) n)

theorem after (H : HeadData V) (l m : Num V) :
    number H l < number H (offset H (bump H l) m) := by
  change HeadClock.cast H l < HeadClock.cast H (offset H (bump H l) m)
  rw [offset_cast,bump_cast]
  exact (lt_next H _).trans_le (grows H _ _)

theorem shifted {m r : Num V} (l : Num V) (p : number H m < number H r) :
    number H (offset H (bump H l) m) < number H (offset H (bump H l) r) := by
  change HeadClock.cast H (offset H _ m) < HeadClock.cast H (offset H _ r)
  rw [offset_cast,offset_cast]
  exact HeadClock.strict H _ (show HeadClock.cast H m < HeadClock.cast H r from p)

theorem place_exists (l : Num V) (p : Good n s) : ∃ u x, Place l s u x := by
  obtain ⟨m,e,_⟩ := natural_le H (p.1.trans_lt (number_lt H n))
  rcases (le_height H s.target).lt_or_eq with h|h
  · obtain ⟨x,q⟩ := low_exists (b:=⟨s.target,h⟩) m (d:=s.digits 1) p.2
    exact ⟨_,_,m,e.symm,.inl ⟨_,rfl,rfl,q⟩⟩
  exact ⟨_,_,m,e.symm,.inr ⟨h,rfl,rfl⟩⟩

theorem Place.bounds (p : Place l s u x) (q : Good n s) :
    number H l ≤ number H u ∧ number H u < number H (stop H l n) := by
  have cut : number H (offset H (bump H l) n) < number H (stop H l n) := bump_gt H _
  obtain ⟨m,e,⟨_,_,rfl,_⟩|⟨_,rfl,_⟩⟩ := p
  · exact ⟨le_rfl,(after H _ _).trans cut⟩
  refine ⟨(after H _ _).le,?_⟩
  rcases (e.symm.trans_le q.1).lt_or_eq with h|h
  · exact (shifted _ h).trans cut
  rw [number_inj H h]
  exact cut

theorem Place.unique (p : Place l s u x) (q : Place l s v y) : u = v ∧ x = y := by
  obtain ⟨m,e,h⟩ := p
  obtain ⟨r,f,k⟩ := q
  obtain rfl := number_inj H (e.symm.trans f)
  rcases h with ⟨b,g,rfl,t⟩|⟨g,rfl,rfl⟩ <;> rcases k with ⟨c,j,rfl,w⟩|⟨j,rfl,rfl⟩
  · obtain rfl : b = c := Subtype.ext (g.symm.trans j)
    exact ⟨rfl,t.unique w⟩
  · exact (b.property.ne (g.symm.trans j)).elim
  · exact (c.property.ne (j.symm.trans g)).elim
  exact ⟨rfl,rfl⟩

theorem digit_lt {d e : Axis H} (p : restore d < restore e) : d < e := by
  have z := (DiagramCode.mark_lt (restore_valid d) (restore e)).mpr p
  rw [← place_val,← place_val,place_restore,place_restore] at z
  exact z

theorem index_lt (p : s < t) :
    s.target < t.target ∨ s.target = t.target ∧
      (s.digits 0 < t.digits 0 ∨ s.digits 0 = t.digits 0 ∧ s.digits 1 < t.digits 1) := by
  rcases earlier.mp p with h|⟨e,h⟩
  · exact .inl h
  refine .inr ⟨e,?_⟩
  rcases Prod.Lex.lt_iff.mp h with l|⟨_,i,b,d⟩
  · exact (l.ne (Subsingleton.elim _ _)).elim
  fin_cases i
  · exact .inl (digit_lt d)
  have q : restore (s.digits 0) = restore (t.digits 0) := b 0 (by decide)
  have g := congrArg (place H) q
  rw [place_restore,place_restore] at g
  exact .inr ⟨g,digit_lt d⟩

theorem Place.lt (p : Place l s u x) (q : Place l t v y) (h : s < t) :
    number H u < number H v ∨ u = v ∧ x < y := by
  obtain ⟨m,e,c⟩ := p
  obtain ⟨r,f,d⟩ := q
  have k := index_lt h
  rw [e,f,(number_inj H).eq_iff] at k
  rcases c with ⟨b,g,rfl,w⟩|⟨g,rfl,rfl⟩ <;> rcases d with ⟨z,j,rfl,a₀⟩|⟨j,rfl,rfl⟩
  · rw [g,j,show b.val = z.val ↔ b = z from Subtype.val_inj] at k
    exact .inr ⟨rfl,w.lt a₀ k⟩
  · exact .inl (after H _ _)
  · rw [g,j] at k
    exact (z.property.not_ge (k.elim le_of_lt (fun h => h.1.le))).elim
  rw [g,j] at k
  rcases (k.resolve_left (lt_irrefl _)).2 with a|⟨rfl,a⟩
  · exact .inl (shifted _ a)
  exact .inr ⟨rfl,a⟩

end
#print axioms Place.lt
end OmegaY.PTO.Gap.Thin.GOne
