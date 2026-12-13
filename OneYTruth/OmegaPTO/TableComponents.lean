import OneYTruth.OmegaPTO.TableTriangle

/-!
# Positive requests and threshold components

An edge of a threshold graph always has an eligible earlier endpoint.
A connected pair is characterized by a common earlier vertex with
direct edges to both. The proof of transitivity is exactly where the
same-target triangle property enters.
-/
namespace OmegaY.PTO.Table

variable {K n r c u k i a b x y z : Nat} {M : Table K} {H s t : Word K}

theorem Payment.old_preserved (h : Payment r n M c u k H) (ir : i < r)
    (xy : x ≤ y) (yn : y < n) :
    ↑(Word.shift c u t) ≤ fire M c u k H i (old c u x) (old c u y) ↔ ↑t ≤ M i x y := by
  rw [h.toValid.fire_old h.cu ir xy yn,Price.le_shift]

/-- Every admissible endpoint request with any weaker control is paid.
On the frozen side this is a consequence of (A), not a new edge. -/
theorem Payment.weaker (h : Payment r n M c u k H) (ir : i < r)
    (xu : x < u) (f : t.Fits x) (ctrl : ↑s ≤ M k c u)
    (low : i < k ∨ i = k ∧ t < s) (e : ↑t ≤ M i x u) :
    ↑t ≤ fire M c u k H i x (old c u c) := by
  rw [h.pay,WithBot.coe_le_coe] at ctrl
  have l : i < k ∨ i = k ∧ t < H := low.imp_right fun a => ⟨a.1,a.2.trans_le ctrl⟩
  by_cases xc : x < c
  · have q := h.paid_leg ir (f.mono xc.le) l
    have v := (h.triangle ir xc h.cu h.un f q).mpr e
    have w := (h.old_preserved ir xc.le (h.cu.trans h.un)).mpr v
    rwa [old_lt xc,Word.shift_fixed f xc] at w
  · exact (h.endpoint ir (le_of_not_gt xc) xu f).mpr ⟨e,l⟩

/-- The null-length path is allowed only at an admissible vertex.
The diagonal price condition makes this equivalent to a loop. -/
def Edge (n : Nat) (M : Table K) (i : Nat) (t : Word K) (x y : Nat) :=
  x ≤ y ∧ y < n ∧ t.Fits x ∧ ↑t ≤ M i x y

def Joined (n : Nat) (M : Table K) (i : Nat) (t : Word K) (x y : Nat) :=
  ∃ a, Edge n M i t a x ∧ Edge n M i t a y

theorem Edge.loop (e : Edge n M i t x y) (h : Valid r n M) (ir : i < r) :
    Edge n M i t x x := by
  have xn := e.1.trans_lt e.2.1
  refine ⟨le_rfl,xn,e.2.2.1,?_⟩
  rw [h.diag ir xn,WithBot.coe_le_coe]
  exact e.2.2.1.le_full

theorem Edge.joined (e : Edge n M i t x y) (h : Valid r n M) (ir : i < r) :
    Joined n M i t x y := ⟨x,e.loop h ir,e⟩

theorem Edge.trans (e : Edge n M i t x y) (g : Edge n M i t y z)
    (h : Valid r n M) (ir : i < r) : Edge n M i t x z :=
  ⟨e.1.trans g.1,g.2.1,e.2.2.1,(h.tri ir e.1 g.1 g.2.1 e.2.2.1 g.2.2.2).mp e.2.2.2⟩

theorem Edge.shared (e : Edge n M i t x z) (g : Edge n M i t y z)
    (h : Valid r n M) (ir : i < r) (xy : x ≤ y) : Edge n M i t x y :=
  ⟨xy,g.1.trans_lt g.2.1,e.2.2.1,(h.tri ir xy g.1 g.2.1 e.2.2.1 g.2.2.2).mpr e.2.2.2⟩

theorem Joined.symm : Joined n M i t x y → Joined n M i t y x
  | ⟨a,e,g⟩ => ⟨a,g,e⟩

theorem Joined.trans (e : Joined n M i t x y) (g : Joined n M i t y z)
    (h : Valid r n M) (ir : i < r) : Joined n M i t x z := by
  obtain ⟨a,ax,ay⟩ := e
  obtain ⟨b,by',bz⟩ := g
  rcases le_total a b with l|l
  · exact ⟨a,ax,(ay.shared by' h ir l).trans bz h ir⟩
  · exact ⟨b,(by'.shared ay h ir l).trans ax h ir,bz⟩

theorem Joined.fits (e : Joined n M i t x y) : t.Fits y := by
  obtain ⟨_,_,b⟩ := e
  exact b.2.2.1.mono b.1

theorem Joined.bound (e : Joined n M i t x y) : y < n := by
  obtain ⟨_,_,b⟩ := e
  exact b.2.1

theorem Valid.loop (h : Valid r n M) (ir : i < r) (f : t.Fits x) (xn : x < n) :
    Edge n M i t x x := by
  refine ⟨le_rfl,xn,f,?_⟩
  rw [h.diag ir xn,WithBot.coe_le_coe]
  exact f.le_full

theorem Joined.direct (h : Valid r n M) (ir : i < r) (e : Joined n M i t x y)
    (first : ∀ a, Joined n M i t x a → x ≤ a) : Edge n M i t x y := by
  obtain ⟨a,ax,ay⟩ := e
  have eq := le_antisymm ax.1 (first a (ax.joined h ir).symm)
  exact eq ▸ ay

theorem Valid.component_head (h : Valid r n M) (ir : i < r) (f : t.Fits x) (xn : x < n) :
    ∃ a, Joined n M i t x a ∧
      ∀ b, Joined n M i t x b → Edge n M i t a b := by
  classical
  have ne : ∃ a, Joined n M i t x a := ⟨_,(h.loop ir f xn).joined h ir⟩
  have a := Nat.find_spec ne
  refine ⟨_,a,fun b g => (a.symm.trans g h ir).direct h ir ?_⟩
  intro y ey
  exact Nat.find_min' ne (a.trans ey h ir)

/-- Threshold comparison alone is insufficient. Eligibility must also
pass from the higher to the lower threshold. -/
def Below (s t : Word K) : Prop := s ≤ t ∧ ∀ a, t.Fits a → s.Fits a

theorem Edge.weaken (e : Edge n M i t x y) (b : Below s t) : Edge n M i s x y :=
  ⟨e.1,e.2.1,b.2 _ e.2.2.1,(WithBot.coe_le_coe.mpr b.1).trans e.2.2.2⟩

theorem Joined.weaken (e : Joined n M i t x y) (b : Below s t) : Joined n M i s x y := by
  obtain ⟨a,p,q⟩ := e
  exact ⟨a,p.weaken b,q.weaken b⟩

theorem Joined.containment (e : Joined n M i s a x) (g : Joined n M i t b x)
    (h : Valid r n M) (ir : i < r) (w : Below s t) :
    ∀ y, Joined n M i t b y → Joined n M i s a y :=
  fun _ z => e.trans ((g.symm.trans z h ir).weaken w) h ir

inductive Path (n : Nat) (M : Table K) (i : Nat) (t : Word K) : Nat → Nat → Prop
  | step {x y : Nat} : Edge n M i t x y → Path n M i t x y
  | back {x y : Nat} : Path n M i t x y → Path n M i t y x
  | chain {x y z : Nat} : Path n M i t x y → Path n M i t y z → Path n M i t x z

theorem joined_iff_path (h : Valid r n M) (ir : i < r) :
    Joined n M i t x y ↔ Path n M i t x y := by
  constructor
  · rintro ⟨a,ax,ay⟩
    exact .chain (.back (.step ax)) (.step ay)
  · intro p
    induction p with
    | step e => exact e.joined h ir
    | back _ ih => exact ih.symm
    | chain _ _ ih jh => exact ih.trans jh h ir

end OmegaY.PTO.Table
#print axioms OmegaY.PTO.Table.Payment.weaker
#print axioms OmegaY.PTO.Table.joined_iff_path
#print axioms OmegaY.PTO.Table.Valid.component_head

