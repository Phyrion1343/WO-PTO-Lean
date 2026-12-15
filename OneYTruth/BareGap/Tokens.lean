import OneYTruth.BareGap.Board
import OneYTruth.BareGap.Reachable
import OneYTruth.ACA.GeoBridge

/-! Numerical observations of script states. mark and work are existential finite trace predicates. The initial width m and band count d+1 are fixed externally. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Standard
open Scripts Encodable
open Score (Root)
variable {m n i j x y a k c u h l z t : ℕ} {D : Scores}

def band (d _m i r : ℕ) := if i < d then i else d + (r-1)

theorem band_lt (hi : i < d+1) (p : 0 < r) (b : i = d → r ≤ m) :
    band d m i r < d+m := by unfold band; split <;> omega

def tier (d m i r : ℕ) (hi : i < d+1) (p : 0 < r) (b : i = d → r ≤ m) :
    Fin (d+m) := ⟨_,band_lt hi p b⟩

abbrev unpack (z : ℕ) := Denumerable.ofNat Box z
abbrev num (d n : ℕ) (D : Scores) := encode (pack (d+1) (n,D))

def token (d m : ℕ) (i : Fin (d+m)) (A : Box) (a x y : ℕ) :=
  let k := min i.val d
  let D := (Scripts.read A).2 k
  a ≤ x ∧ x < y ∧ y < A.1 ∧ D a x = D a a ∧ 0 < D a a ∧
    D a a ≤ D x y ∧ band d m k (D a a) = i.val

def trace (d m : ℕ) (p : List ℕ) (q : List Cmd) :=
  runB (d+1) q (Codes.run (d+1) m p)

def mark (d m z : ℕ) := ∃ p q, trace d m p q = some (unpack z)

def work (d z t h : ℕ) := ∃ q : List Cmd, ∃ l, q.length = h ∧
  cutB (d+1) l (runB (d+1) q (some (unpack z))) = some (unpack t)

def board (d m : ℕ) : Board ℕ (d+m) where
  width z := (unpack z).1
  mark := mark d m
  edge z i := token d m i (unpack z)
  work := work d

@[simp] theorem unpack_num (d n : ℕ) (D : Scores) :
    unpack (num d n D) = pack (d+1) (n,D) := by
  apply encode_injective
  exact Denumerable.encode_ofNat _

@[simp] theorem width (d m n : ℕ) (D : Scores) :
    (board d m).width (num d n D) = n := by simp only [board,unpack_num]; rfl

theorem shape (d m z : ℕ) : (board d m).Shape z := by
  intro _ _ _ _ e
  exact ⟨e.1,e.2.1,e.2.2.1⟩

theorem to_edge {b : Fin (d+m)} (hi : i < d+1) (xy : x < y) (my : y < n)
    (p : 0 < r) (v : r ≤ D i x y) (t : Root (D i) n x r a)
    (e : band d m i r = b.val) : (board d m).edge (num d n D) b a x y := by
  have j : min b.val d = i := by rw [← e]; unfold band; split <;> omega
  simp only [board,unpack_num,token,j,read_pack hi t.1.le t.1.valid,
    read_pack hi (le_refl a) (t.1.le.trans_lt t.1.valid),read_pack hi xy.le my]
  exact ⟨t.1.le,xy,my,t.1.score,t.2.symm ▸ p,t.2.symm ▸ v,by rw [t.2,e]⟩

theorem of_edge {b : Fin (d+m)} (h : (board d m).edge (num d n D) b a x y) :
    ∃ i r, i < d+1 ∧ x < y ∧ y < n ∧ 0 < r ∧ r ≤ D i x y ∧
      Root (D i) n x r a ∧ band d m i r = b.val := by
  let i := min b.val d
  have hi : min b.val d < d+1 := (min_le_right _ _).trans_lt (Nat.lt_succ_self _)
  have my : y < n := (shape _ _ _ _ _ _ _ h).2.2.trans_eq (width _ _ _ _)
  obtain ⟨ax,xy,_⟩ := shape _ _ _ _ _ _ _ h
  simp only [board,unpack_num,token,read_pack hi ax (xy.trans my),
    read_pack hi (le_refl a) (ax.trans_lt (xy.trans my)),read_pack hi xy.le my] at h
  obtain ⟨_,_,_,e,p,v,t⟩ := h
  exact ⟨i,_,hi,xy,my,p,v,⟨⟨ax,xy.trans my,e⟩,rfl⟩,t⟩

theorem same_band {i k : ℕ} (l : i < k) (b : k < d+1) :
    band d m i r = band d m i h := by simp [band,show i < d by omega]

theorem earlier {b : Fin (d+m)} {i j k r : ℕ} (hi : i < d+1) (hk : k < d+1)
    (hr : 0 < r) (cheap : i < k ∨ i = k ∧ r ≤ j)
    (eq : band d m i r = b.val) {v : Fin (d+m)} (ev : band d m k (j+1) = v.val)
    (l : i = k → a < x) : Cheap d b a v x := by
  unfold band at eq ev
  by_cases z : b < v
  · exact .inl z
  have ik : i = k := by split_ifs at eq ev <;> omega
  exact .inr ⟨Fin.ext (by split_ifs at eq ev <;> omega),by split_ifs at eq ev <;> omega,l ik⟩

#print axioms of_edge
end Standard

end OneY.PairPTO.ACA.Geo.Mixed
