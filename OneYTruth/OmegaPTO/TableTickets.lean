import OneYTruth.OmegaPTO.TableComponents

/-!
# Prefix thresholds, actual tickets, and the issuance split

A prefix is indexed by its last coordinate j. Its threshold is the
minimal monotone completion. In the issuance argument a member equal
to the predecessor label is separated out first: this is the self-tail
case. A mere strict lexicographic comparison does not imply eligibility.
-/
namespace OmegaY.PTO
variable {K n r c u k x y b : Nat} {H s t m : Word K} {i j : Fin K}

namespace Word

def head (j : Fin K) (s : Word K) : Word K := toLex fun i => s (min i j)

theorem head_early (s : Word K) (h : i ≤ j) : head j s i = s i :=
  congrArg s (min_eq_left h)
theorem head_late (s : Word K) (h : j ≤ i) : head j s i = s j :=
  congrArg s (min_eq_right h)

theorem head_head (h : i ≤ j) (s : Word K) : head i (head j s) = head i s :=
  funext fun _ => head_early s ((min_le_right _ _).trans h)

theorem head_eq {j : Fin K} (h : ∀ i, i ≤ j → s i = t i) : head j s = head j t :=
  funext fun _ => h _ (min_le_right _ _)

theorem head_fits (h : Monotone (ofLex s)) (l : s j ≤ x) : Fits (head j s) x :=
  ⟨fun _ _ ik => h (min_le_min ik le_rfl),fun _ => (h (min_le_right _ _)).trans l⟩

theorem head_below (h : Monotone (ofLex s)) (j : Fin K) :
    Table.Below (head j s) s :=
  ⟨Pi.toLex_monotone (fun _ => h (min_le_left _ _)),fun _ f => head_fits h (f.2 j)⟩

theorem prefix_below (h : Monotone (ofLex s)) (ij : i ≤ j) :
    Table.Below (head i s) (head j s) := by
  have m := (head_fits h (le_refl (s j))).1
  rw [← head_head ij s]
  exact head_below m _

theorem sibling_below (h : Monotone (ofLex s)) (e : ∀ i, i < j → s i = t i)
    (l : s j ≤ t j) : Table.Below (head j s) (head j t) := by
  constructor
  · apply Pi.toLex_monotone
    intro a
    change s (min a j) ≤ t (min a j)
    rcases lt_or_eq_of_le (min_le_right a j) with lt|eq
    · exact (e _ lt).le
    · rwa [eq]
  · intro x f
    apply head_fits h
    have := f.2 j
    rw [head_early _ le_rfl] at this
    exact l.trans this

def prior (H : Word K) (j : Fin K) := head j (debit H (H j) j)

theorem prior_early (ij : i < j) : prior H j i = H i := by
  rw [prior,head_early _ ij.le]
  simp [debit,ij]

theorem prior_late (ji : j ≤ i) : prior H j i = H j - 1 := by
  rw [prior,head_late _ ji]
  simp [debit]

theorem prior_eq (H : Word K) (j : Fin K) (x : Nat) :
    prior H j = head j (debit H x j) := by
  refine head_eq fun i h => ?_
  rcases lt_or_eq_of_le h with e|rfl
  · simp [debit,e]
  · simp [debit]

theorem prior_fit (h : CanLower H j) (f : H.Fits c) :
    Fits (prior H j) (H j - 1) := by
  rw [prior_eq H j c]
  apply head_fits (debit_fits h f).1
  simp [debit]

theorem prior_below (h : CanLower H j) (f : H.Fits c) :
    Table.Below (prior H j) (head j H) := by
  have a := prior_fit h f
  rw [← show head j (prior H j) = prior H j from head_head le_rfl _]
  exact sibling_below a.1 (fun _ e => prior_early e)
    (by rw [prior_late le_rfl]; omega)

theorem prior_interval (m' : Monotone (ofLex m)) (p : prior H j ≤ m)
    (q : ¬ head j H ≤ m) : head j m = prior H j := by
  obtain ⟨k,e,g⟩ := lt_of_not_ge q
  change m k < head j H k at g
  have jk : j ≤ k := by
    by_contra! kj
    apply p.not_gt
    refine ⟨k,fun i ik => ?_,?_⟩
    · change m i = prior H j i
      rw [prior_early (ik.trans kj),← head_early H (ik.trans kj).le]
      exact e i ik
    · change m k < prior H j k
      rw [prior_early kj,← head_early H kj.le]
      exact g
  have pre (i) (ij : i < j) : m i = H i := by
    rw [← head_early H ij.le]
    exact e i (ij.trans_le jk)
  have eq : m j = H j - 1 := by
    have l : m j ≤ m k := m' jk
    rw [head_late _ jk] at g
    by_contra ne
    apply p.not_gt
    refine ⟨j,fun i ij => (pre i ij).trans (prior_early ij).symm,?_⟩
    change m j < prior H j j
    rw [prior_late le_rfl]
    omega
  funext i
  rcases lt_or_ge i j with ij|ji
  · rw [head_early _ ij.le,prior_early ij,pre i ij]
  · rw [head_late _ ji,prior_late ji,eq]

end Word

namespace Table
variable {M : Table K}

/-- A request for a prefix ticket comes from an actual non-diagonal
edge, in the component of the designated vertex. -/
def Ticket (n : Nat) (M : Table K) (k : Nat) (j : Fin K) (s : Word K) (x : Nat) :=
  ∃ a b, ∃ m : Word K, a < b ∧ b < n ∧ M k a b = (↑m : Price K) ∧
    Word.head j m = s ∧ Joined n M k s x a

theorem ticket_of_edge (h : Valid r n M) (kr : k < r) (xy : x < y) (yn : y < n)
    (pay : M k x y = ↑H) (j : Fin K) : Ticket n M k j (Word.head j H) x := by
  have f := h.shape kr xy.le yn _ pay
  have a := (Word.head_below f.1 j).2 _ f
  exact ⟨x,y,H,xy,yn,pay,rfl,(h.loop kr a (xy.trans yn)).joined h kr⟩

theorem Ticket.weaken (a : Ticket n M k j s x) (h : Valid r n M)
    (kr : k < r) (ij : i ≤ j) : Ticket n M k i (Word.head i s) x := by
  obtain ⟨a,b,m,ab,bn,pay,rfl,e⟩ := a
  have f := h.shape kr ab.le bn _ pay
  rw [Word.head_head ij]
  exact ⟨a,b,m,ab,bn,pay,rfl,e.weaken (Word.prefix_below f.1 ij)⟩

theorem Ticket.move (a : Ticket n M k j s x) (h : Valid r n M)
    (kr : k < r) (e : Joined n M k s x y) : Ticket n M k j s y := by
  obtain ⟨a,b,m,ab,bn,pay,rfl,g⟩ := a
  exact ⟨a,b,m,ab,bn,pay,rfl,e.symm.trans g h kr⟩

theorem Ticket.bound (a : Ticket n M k j s x) : s.Fits x := by
  obtain ⟨a,b,m,ab,bn,pay,rfl,g⟩ := a
  exact g.symm.fits

namespace Payment
variable (h : Payment r n M c u k H)
include h

theorem prefix_ticket (j : Fin K) :
    Ticket n M k j (Word.head j H) c :=
  ticket_of_edge h.toValid h.kr h.cu h.un h.pay j

theorem prior_parent (ij : i < j) :
    Ticket n M k i (Word.head i (Word.prior H j)) c := by
  rw [show Word.head i (Word.prior H j) = Word.head i H from
    Word.head_eq (fun _ a => Word.prior_early (a.trans_lt ij))]
  exact h.prefix_ticket _

theorem prior_component (l : Word.CanLower H j)
    (absent : ¬ Ticket n M k j (Word.prior H j) c)
    (foreign : ¬ Joined n M k (Word.prior H j) c (H j - 1)) (x : Nat) :
    Joined n M k (Word.prior H j) c x ↔ Joined n M k (Word.head j H) c x := by
  refine ⟨?_,fun e => e.weaken (Word.prior_below l h.fits)⟩
  rintro ⟨a,ac,ax⟩
  have mem := (ac.joined h.toValid h.kr).symm
  have eligible : (Word.head j H).Fits a := by
    apply Word.head_fits h.fits.1
    have b := mem.fits.2 j
    rw [Word.prior_late le_rfl] at b
    have ne : a ≠ H j - 1 := fun e => foreign (e ▸ mem)
    omega
  have upgrade {y : Nat} (e : Edge n M k (Word.prior H j) a y) :
      Edge n M k (Word.head j H) a y := by
    rcases lt_or_eq_of_le e.1 with ay|eq
    · refine ⟨e.1,e.2.1,eligible,?_⟩
      by_contra no
      have pos := e.2.2.2
      cases w : M k a y using WithBot.recBotCoe with
      | bot => rw [w] at pos; exact WithBot.not_coe_le_bot _ pos
      | coe m =>
        rw [w,WithBot.coe_le_coe] at pos no
        have f := h.shape h.kr ay.le e.2.1 _ w
        exact absent ⟨a,y,m,ay,e.2.1,w,Word.prior_interval f.1 pos no,mem⟩
    · subst y
      exact h.toValid.loop h.kr eligible e.2.1
  exact ⟨a,upgrade ac,upgrade ax⟩

theorem issuance_split (l : Word.CanLower H j) :
    Ticket n M k j (Word.prior H j) c ∨
    Joined n M k (Word.prior H j) c (H j - 1) ∨
    ∀ x, Joined n M k (Word.prior H j) c x ↔ Joined n M k (Word.head j H) c x := by
  by_cases t : Ticket n M k j (Word.prior H j) c
  · exact .inl t
  right
  by_cases g : Joined n M k (Word.prior H j) c (H j - 1)
  · exact .inl g
  exact .inr (h.prior_component l t g)

end Payment
end Table
end OmegaY.PTO
#print axioms OmegaY.PTO.Table.Payment.issuance_split

