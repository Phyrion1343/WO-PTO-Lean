import OneYTruth.WeakTR.Route

/-! No need to assume separate protection of hidden panels outside the active branch. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}

theorem consecutive {K : ℕ} (h : Hit s K k c) (d : anc s 0 c (last s))
    (w : Usable s e y) (l : y < last s) :
    (e.map (column h b)).g = column h b e.g ∧
    (e.map (column h b)).D = column h b e.D ∧
    (e.map (column h b)).d = column h b e.d ∧ e.D ≠ c := by
  obtain a|a := w.sleep.separate d l.le
  · have a₀ : c ≤ e.g := a.trans (Nat.le_succ _)
    have a₁ : c < e.D := lt_of_le_of_lt a₀ (Nat.lt_succ_self _)
    have a₂ : c < e.d := a₁.trans (Nat.lt_succ_self _)
    change column h b e.f + 1 = column h b e.g ∧ column h b e.f + 2 = column h b e.D ∧
      column h b e.f + 3 = column h b e.d ∧ e.D ≠ c
    simp only [column,(cut h).parentCopy_bad b a,(cut h).parentCopy_bad b a₀,
      (cut h).parentCopy_bad b a₁.le,(cut h).parentCopy_bad b a₂.le]
    unfold Entry.g Entry.D Entry.d at *
    omega
  have a₀ : e.g < c := (Nat.lt_succ_self _).trans ((Nat.lt_succ_self _).trans a)
  have a₁ : e.D < c := (Nat.lt_succ_self _).trans a
  have a₂ : e.f < c := (Nat.lt_succ_self _).trans a₀
  change column h b e.f + 1 = column h b e.g ∧ column h b e.f + 2 = column h b e.D ∧
    column h b e.f + 3 = column h b e.d ∧ e.D ≠ c
  unfold column
  rw [(cut h).parentCopy_good b a₂,(cut h).parentCopy_good b a₀,
    (cut h).parentCopy_good b a₁,(cut h).parentCopy_good b a]
  exact ⟨rfl,rfl,rfl,a₁.ne⟩

theorem Cold.leg (h : Hit s 0 k c) (l : b ≤ N) (v : x < last s)
    (t : x ≠ c ∨ k = 0) (i : ℕ) :
    par (expand s N) i (column h b x) = (par s i x).map (column h b) := by
  obtain d|rfl := t
  · let C := badAtTerminalContext (word s) h
    refine (expandValues_parent_of_badRoot s.values s.legal N h.search 0 i (fresh h l v)).trans ?_
    change C.parent i (C.coordinates.parentCopy b x) = _
    exact C.parent_parentCopy_nonroot v d b i
  exact (column_rows h l v 0 i (fun _ => Nat.zero_le _)).2

theorem Cold.whole (h : Hit s 0 k c) (p : top s c = 1 ∨ k = 0) (l : b ≤ N) :
    Carry s (expand s N) (last s) (column h b) := by
  refine ⟨mono h b,fun v => (profile h l v).1.symm.le,fun v => (profile h l v).2,
    fun v => path h l (.inl v),fun d v => link h d l v,fun d v => allRows h d l v,
    ?_,?_,?_,?_⟩
  · intro x y i w g v
    rw [(profile h l v).1,(profile h l (w.lt.trans v)).1]; exact g
  · intro x y z i w g v
    rw [(profile h l (w.lt.trans (g.lt.trans v))).1]; exact link h g l v
  · intro x y z w t v
    have j : x ≠ c ∨ k = 0 := p.imp_left fun a q => by
      subst c
      exact (by decide : (2:ℕ) ≠ 1) (w.top.symm.trans a)
    rw [(profile h l ((w.above rfl t).lt.trans v)).1]
    refine Chip.of_top ((profile h l v).1.trans w.ht) ((profile h l v).2.trans w.top) ?_ ?_
    · rw [leg h l v j,show par s 0 x = some z from w.bottom]; rfl
    intro i u r
    rw [leg h l v j,show par s i x = some y from w.inner i u r]; rfl
  intro e y w v
  have d : anc s k c (last s) := .direct h.1
  obtain ⟨g,D,a,u⟩ := consecutive (b:=b) h (down d (Nat.zero_le _)) w v
  refine ⟨g,D,a,?_⟩
  rw [leg h l (w.work.lt.trans (w.later.trans v)) (.inl u),w.third]; rfl

theorem Hot.whole (h : Hot s a H p) (l : b ≤ N) :
    Carry s (expand s N) (last s) (h.atCol b) := by
  refine ⟨fun _ _ d => RootIndexed.parentCopy_strict_mono _ b d,h.deeper l,
    h.tip l,fun v => h.low (Nat.zero_le _) v l,fun d v => h.link d v l,
    fun d v => h.allRows d v l,fun d e v => h.room d e v l,
    fun w k v => h.toll w k v l,fun t d v => h.other t d v l,?_⟩
  intro e y w v
  have d := h.leaf.above h.base h.pos
  obtain ⟨g,D,z,u⟩ := consecutive (b:=b) h.hit (down d (Nat.zero_le _)) w v
  refine ⟨g,D,z,?_⟩
  rw [h.bottom u (w.work.lt.trans (w.later.trans v)) l,w.third]; rfl

#print axioms Cold.whole
#print axioms Hot.whole

end Seed

end OneY.WeakTR
