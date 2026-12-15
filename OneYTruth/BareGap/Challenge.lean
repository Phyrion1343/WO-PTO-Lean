import OneYTruth.BareGap.Width

/-! # Extracting a fixed-width bound from local control rules (§4.4)
Administrative instructions decrease natural fuel. All other accepted
steps use the actual relation R on score tables. In particular induction
is on the round tree before taking ordinals, with no rescaling of its
rank. The question may concern a receipt other than the most recent one. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO Ordinal
variable {A S : Type} {P : A → A → Prop} {n m : ℕ}

structure Control {A : Type} (P : A → A → Prop) (n m : ℕ) (S : Type) where
  safe : S → Prop
  receipts : S → Set A
  point : S → ℕ × Scores
  fuel : S → ℕ
  init : A → S → Prop
  step : S → S → Prop
  ask : S → A → Prop
  reply : S → A → A → S → Prop
  beginRun : ∀ x, ∃ s, init x s
  entry : ∀ {x s}, init x s → safe s ∧ receipts s = {x} ∧ point s = start m
  progress : ∀ {s}, safe s → (∃ t, step s t) ∨ ∃ u, ask s u
  move : ∀ {s t}, safe s → step s t → safe t ∧ receipts t ⊆ receipts s ∧
    (R n (point t) (point s) ∨ point t = point s ∧ fuel t < fuel s)
  reads : ∀ {s u}, safe s → ask s u → u ∈ receipts s
  answers : ∀ {s u}, safe s → ask s u → ∀ y, P y u → ∃ t, reply s u y t
  accept : ∀ {s u y t}, safe s → ask s u → P y u → reply s u y t →
    safe t ∧ receipts t ⊆ insert y (receipts s) ∧ R n (point t) (point s)

namespace Control
variable (M : Control P n m S)

def Supports (s : S) (x : A) : Prop :=
  M.safe s ∧ ∀ u ∈ M.receipts s, u = x ∨ P x u

theorem lower_reply [IsTrans A P] {s : S} {x u y : A} (h : M.Supports s x)
    (a : M.ask s u) (p : P y x) :
    ∃ t, M.reply s u y t ∧ M.Supports t y ∧ R n (M.point t) (M.point s) := by
  have l : ∀ w ∈ M.receipts s, P y w := by
    intro w hw
    rcases h.2 _ hw with rfl|q
    · exact p
    exact _root_.trans p q
  have e := l u (M.reads h.1 a)
  obtain ⟨t,r⟩ := M.answers h.1 a y e
  obtain ⟨ok,sub,drop⟩ := M.accept h.1 a e r
  refine ⟨t,r,⟨ok,?_⟩,drop⟩
  intro w hw
  exact (sub hw).imp id (l w)

theorem next [IsTrans A P] {s : S} {x : A} (h : M.Supports s x) :
    ∀ y, P y x → ∃ t, M.Supports t y ∧ R n (M.point t) (M.point s) := by
  induction s using (InvImage.wf M.fuel Nat.lt_wfRel.wf).induction with
  | h s ih =>
    rcases M.progress h.1 with ⟨t,e⟩|⟨u,a⟩
    · obtain ⟨ok,sub,drop|⟨eq,lt⟩⟩ := M.move h.1 e
      · intro y p
        refine ⟨t,⟨ok,?_⟩,drop⟩
        intro w hw
        right
        rcases h.2 _ (sub hw) with rfl|q
        · exact p
        exact _root_.trans p q
      rw [← eq]
      exact ih t lt ⟨ok,fun w hw => h.2 _ (sub hw)⟩
    intro y p
    obtain ⟨t,_,ok,d⟩ := M.lower_reply h a p
    exact ⟨_,ok,d⟩

theorem rank_at [IsWellOrder A P] {b : ℕ × Scores} (a : Acc (R n) b) :
    ∀ s x, M.point s = b → M.Supports s x → typein P x ≤ a.rank := by
  induction a with
  | intro b l ih =>
    rintro s x rfl h
    apply le_of_forall_lt
    intro z u
    obtain ⟨y,rfl⟩ := typein_surj P (u.trans (typein_lt_type P x))
    obtain ⟨t,f,d⟩ := M.next h y ((typein_lt_typein P).mp u)
    exact (ih _ d t y rfl f).trans_lt (Acc.rank_lt_of_rel (Acc.intro _ l) d)

include M in
theorem source_rank [IsWellOrder A P] (hn : 0 < n) (x : A) :
    typein P x ≤ roundRank hn m := by
  obtain ⟨s,k⟩ := M.beginRun x
  obtain ⟨h,t,e⟩ := M.entry k
  exact M.rank_at (b := start m) (round_accessible hn _) s x e
    ⟨h,by rw [t]; intro u p; exact .inl p⟩

include M in
theorem bound [IsWellOrder A P] (hn : 0 < n) :
    type P ≤ roundRank hn (m+1) := by
  apply le_of_forall_lt
  intro z l
  obtain ⟨x,rfl⟩ := typein_surj P l
  exact (M.source_rank hn x).trans_lt (roundRank_strict hn (Nat.lt_succ_self m))

end Control

abbrev Domain (Q : Declared.Order) := {x // Descent.inside OneY.PairPTO.ACA.standard Q.dom x}
def edge (Q : Declared.Order) (x y : Domain Q) :=
  OneY.PairPTO.ACA.standard Q.rel x.val y.val

def Compiled (n : ℕ) (Q : Declared.Order) :=
  ∃ (m : ℕ) (S : Type), Nonempty (Control (edge Q) n m S)

theorem Compiled.strict {Q : Declared.Order} (hn : 0 < n) (p : Compiled n Q) :
    Q.otp < seedRank (n+1) := by
  letI : IsWellOrder (Domain Q) (edge Q) := Q.wo
  obtain ⟨m,S,⟨M⟩⟩ := p
  exact (M.bound hn).trans_lt (roundRank_lt hn (m+1))

#print axioms Control.bound
#print axioms Compiled.strict
end OmegaY.PTO.Gap.Thin.Bare
