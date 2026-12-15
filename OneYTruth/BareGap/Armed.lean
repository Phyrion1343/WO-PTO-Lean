import OneYTruth.BareGap.Capture

/-! A block with all slots linked to the endpoint. Four strictly ascending links suffice for the numerical margin. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {l : Fin r} {p q : Grade r m}

def Armed (w : B.State L) (l : Fin r) (a y : Dot (r+1) m) :=
  ∀ j, Line l.val (w.slot a j) (w.slot a j) y

theorem ground (e : Line i x x y) : Line 0 x x y := by
  rcases Nat.eq_zero_or_pos i with h|h
  · subst i; exact e
  exact e.lower h

theorem Armed.between (h : Armed w l a y) (u : a ∈ w.ord)
    {i j : Fin (L+1)} (e : i < j) :
    Line l.val (w.slot a i) (w.slot a i) (w.slot a j) :=
  (h i).before (h j) (w.inside _ u e).le (w.inside _ u e)

theorem depth_of_four {b d z : Dot (r+1) m}
    (p : Line 0 a a b) (q : Line 0 b b c) (t : Line 0 c c d) (k : Line 0 d d z) :
    Bar 0 2 d z := by
  obtain ⟨i,v⟩ := slice {a,b,c,d,z} 0
  have hi (x) (u : x ∈ ({a,b,c,d,z} : Finset _)) := v.1 x u
  have ha := hi a (by simp)
  have hb := hi b (by simp)
  have hc := hi c (by simp)
  have hd := hi d (by simp)
  have hz := hi z (by simp)
  have rel := (stage (r+1) m i).valid.valid.layer p.shape.1
  have inc {x y : Dot (r+1) m} (f : Line 0 x x y) (hx : x.Alive i)
      (hy : y.Alive i) := (aligned f hx hy).trans_lt
    (rel.strict ((pos_lt hx hy).mp f.shape.2.2) (born_le _ hy))
  have p₁ := inc p ha hb
  have p₂ := inc q hb hc
  have p₃ := inc t hc hd
  have p₀ : 0 < (stage (r+1) m i).D 0 (a.atCol i) (a.atCol i) := rel.diag (born_le _ ha)
  exact ⟨_,k.shape.1,hd,hz,k.shape.2.2,le_trans (by omega) (aligned k hd hz)⟩

theorem Armed.tall (h : Armed w l a y) (u : a ∈ w.ord)
    {j : Fin (L+1)} (e : 3 ≤ j.val) : Tall (w.slot a j) :=
  (depth_of_four
    (ground (h.between u (i:=0) (j:=⟨1,by omega⟩) (show 0 < (1:ℕ) by decide)))
    (ground (h.between u (j:=⟨2,by omega⟩) (show 1 < (2:ℕ) by decide)))
    (ground (h.between u (j:=j) (show 2 < j.val from e)))
    (ground (h j))).tall.1

theorem Armed.paid (h : Armed w l a x) (u : a ∈ w.ord)
    {j : Fin (L+1)} (e : 3 ≤ j.val) (t : Bar r i x y) :
    (Grade.pin l (w.slot a j)).Paid N x y :=
  ⟨(ground (h j)).low (h.tall u e),(t.lower l.isLt).down (h j) (h j).shape.2.2.le⟩

theorem Flow.armed (d : Flow w u f p) (a' : a ∈ w.ord)
    (b : p.pass l (w.slot a (Fin.last L))) :
    Armed u l (f a) u.b ↔ Armed w l a w.b := by
  have s := d.slots _ a' (w.below _ (ordinal a').mem)
  have g (j) : p.pass l (w.slot a j) := by
    cases p with
    | lit => contradiction
    | top => trivial
    | pin i v =>
      exact Or.imp_right (fun h => ⟨h.1,(w.inside _ a').monotone
        (Fin.le_last j) |>.trans h.2⟩) b
  unfold Armed
  rw [s]
  exact forall_congr' fun j => ⟨d.backEnd _ _ (w.active _ a' _) (g j),
    d.arms _ _ (w.active _ a' _) (g j)⟩

theorem View.armed (d : View w c u f) (a' : a ∈ w.ord) (lt : a < c) :
    Armed u l (f a) u.b ↔ Armed w l a c := by
  have m (j) : w.slot a j ∈ w.low c := mem_low.mpr ⟨w.active a a' j,d.cut.whole _ a' lt j⟩
  unfold Armed
  rw [d.slots _ a' lt]
  exact forall_congr' fun j => ⟨d.ret _ _ (m j),d.full _ _ (m j) _ (m j)⟩

end OmegaY.PTO.Gap.Comp.Plane
