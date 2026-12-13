import OneYTruth.OmegaPTO.TableInsert

/-!
# Seven-point start and the two MAX payments

A scene keeps the entire finite saturated table and the ordered packages
representing the current original points. Its decoded relation is closed
downward. An actual request, even with a non-maximal control, admits both
payments. The second payment is on the reserved bridge band.
-/
namespace OmegaY.PTO
open Keys Table

structure Scene (K r : Nat) where
  n : Nat
  m : Nat
  p : Pack
  M : Table K

namespace Scene
variable {K r i j c u x y : Nat} {q t : Key K Nat} {s : Scene K r}
  {a b : Word K}

def Ready (s : Scene K r) : Prop :=
  Valid (2*r+1) s.m s.M ∧ ∀ x, x < s.n → s.p.A x < s.m ∧
    ↑(Word.full K 0) ≤ s.M (2*r) (s.p.B x) (s.p.A x)

def R (s : Scene K r) (i : Nat) (q : Key K Nat) (x y : Nat) : Prop :=
  i < r ∧ Fits q x ∧ x < y ∧ y < s.n ∧
    ↑(s.p.code q) ≤ s.M (Pack.band i q) (s.p.A x) (s.p.B y)

def start (K r) : Scene K r where
  n := 2
  m := 7
  M := complete K
  p := {
    B := fun z => 3*z+1
    P := fun z => 3*z+2
    A := fun z => 3*z+3
    pos := by intro z; omega
    bp := by intro z; omega
    pa := by intro z; omega
    sep := by intro x y l; omega }

theorem start_ready (K r) : Ready (start K r) := by
  refine ⟨complete_valid K _ _,fun x l => ⟨?_,?_⟩⟩
  · change x < 2 at l
    change 3*x+3 < 7
    omega
  · exact WithBot.coe_le_coe.mpr (((Word.full_fits K 0).mono (Nat.zero_le _)).le_full)

theorem start_all (K r i) (ir : i < r) : (start K r).R i (high K Nat) 0 1 := by
  refine ⟨ir,high_fits _,by decide,by change 1 < 2; decide,?_⟩
  exact WithBot.coe_le_coe.mpr ((((start K r).p.code_fits (high_fits 0)).mono
    ((start K r).p.pa _).le).le_full)

theorem below_bridge (ir : i < r) (q : Key K Nat) : Pack.band i q < 2*r := by
  have l := Pack.band_bound i q
  omega

theorem weaken (h : s.Ready) (req : s.R i q x y) (f : Fits t x) (le : t ≤ q) :
    s.R i t x y := by
  rcases lt_or_eq_of_le le with lt|rfl
  · obtain ⟨ir,g,xy,yn,price⟩ := req
    refine ⟨ir,f,xy,yn,?_⟩
    rcases s.p.earlier (i:=i) (j:=i) f g (.inr ⟨rfl,lt⟩) with l|⟨e,v⟩
    · have pos := ne_bot_of_le_ne_bot WithBot.coe_ne_bot price
      have b := (s.p.ba y).trans (h.2 y yn).1
      rw [h.1.lower l (Nat.lt_succ_of_lt (below_bridge ir q)) (s.p.sep xy).le b pos]
      exact WithBot.coe_le_coe.mpr (((s.p.code_fits f).mono (s.p.pa _).le).le_full)
    · rw [e]
      exact (WithBot.coe_le_coe.mpr v.le).trans price
  · exact req

def extra (s : Scene K r) (c u : Nat) : Nat := s.p.B u - s.p.A c
def more (s : Scene K r) (c u : Nat) : Nat := s.p.B u - s.p.B c

noncomputable def middle (s : Scene K r) (c u i : Nat) (q : Key K Nat) (a : Word K) :=
  fire s.M (s.p.A c) (s.p.B u) (Pack.band i q) a

noncomputable def next (s : Scene K r) (cu : c < u) (i : Nat) (q : Key K Nat)
    (a b : Word K) : Scene K r where
  n := s.n+(u-c)
  m := s.m + s.extra c u + s.more c u
  p := s.p.insert cu
  M := fire (s.middle c u i q a) (s.p.B c) (s.p.B u) (2*r) b

structure Two (s : Scene K r) (c u i : Nat) (q : Key K Nat) (a b : Word K) : Prop where
  ready : s.Ready
  req : s.R i q c u
  first : Payment (2*r+1) s.m s.M (s.p.A c) (s.p.B u) (Pack.band i q) a
  second : Payment (2*r+1) (s.m + s.extra c u) (s.middle c u i q a)
    (s.p.B c) (s.p.B u) (2*r) b

theorem pays (h : s.Ready) (req : s.R i q c u) : ∃ a b, s.Two c u i q a b := by
  have cu := req.2.2.1
  have un := req.2.2.2.1
  have pos := req.2.2.2.2
  have ir := req.1
  have bound := (s.p.ba u).trans (h.2 u un).1
  cases e : s.M (Pack.band i q) (s.p.A c) (s.p.B u) using WithBot.recBotCoe with
  | bot => simp [e] at pos
  | coe a =>
    have f : Payment (2*r+1) s.m s.M (s.p.A c) (s.p.B u) (Pack.band i q) a :=
      ⟨h.1,s.p.sep cu,bound,Nat.lt_succ_of_lt (below_bridge ir q),e⟩
    have bridge := (h.2 c (cu.trans un)).2
    have keep := (f.old_preserved (Nat.lt_succ_self _) (s.p.ba _).le
      (h.2 c (cu.trans un)).1).mpr bridge
    rw [old_lt (s.p.ba c),old_cut (s.p.sep cu)] at keep
    change ↑(Word.shift (s.p.A c) (s.p.B u) (Word.full K 0)) ≤
      s.middle c u i q a (2*r) (s.p.B c) (s.p.B u) at keep
    cases d : s.middle c u i q a (2*r) (s.p.B c) (s.p.B u) using WithBot.recBotCoe with
    | bot => simp [d] at keep
    | coe b =>
      exact ⟨a,b,h,req,f,f.fired,s.p.strict cu,bound.trans_le (Nat.le_add_right _ _),
        Nat.lt_succ_self _,d⟩

end Scene
end OmegaY.PTO
#print axioms OmegaY.PTO.Scene.weaken
#print axioms OmegaY.PTO.Scene.pays

