import OneYTruth.OmegaPTO.TableScene

/-!
# Preservation through two payments

The original packages are shifted twice. Every point strictly below u
is retained as a literal left copy. The comparison with the first control
uses the strict encoding, whereas all second payments use lower bands.
-/
namespace OmegaY.PTO.Scene.Two
open Keys Table
variable {K r i j c u x y : Nat} {q t : Key K Nat} {s : Scene K r}
  {a b w : Word K}

variable (d : s.Two c u i q a b)
include d

theorem cu : c < u := d.req.2.2.1
theorem un : u < s.n := d.req.2.2.2.1

theorem old_price (jl : j < 2*r+1) (xy : x ≤ y) (ym : y < s.m)
    (e : ↑w ≤ s.M j x y) :
    ↑(Word.shift (s.p.B c) (s.p.B u) (Word.shift (s.p.A c) (s.p.B u) w)) ≤
      (s.next d.cu i q a b).M j (s.p.move c u x) (s.p.move c u y) := by
  have f := d.first.old_preserved (t:=w) jl xy ym
  have bound : old (s.p.A c) (s.p.B u) y < s.m + s.extra c u := by
    unfold old extra
    split <;> omega
  exact (d.second.old_preserved jl ((old_strict _ _).monotone xy) bound).mpr (f.mpr e)

theorem old_ready (yn : y < s.n) :
    s.p.move c u (s.p.A y) < (s.next d.cu i q a b).m ∧
    ↑(Word.full K 0) ≤ (s.next d.cu i q a b).M (2*r) (s.p.move c u (s.p.B y))
      (s.p.move c u (s.p.A y)) := by
  obtain ⟨am,bridge⟩ := d.ready.2 y yn
  constructor
  · change s.p.move c u (s.p.A y) < s.m + s.extra c u + s.more c u
    unfold Pack.move extra more
    simp only [Function.comp_apply,old]
    split_ifs <;> omega
  · have e := d.old_price (Nat.lt_succ_self _) (s.p.ba _).le am bridge
    rw [Word.shift_fixed (Word.full_fits K 0) ((s.p.pos c).trans (s.p.ba c)),
      Word.shift_fixed (Word.full_fits K 0) (s.p.pos c)] at e
    exact e

theorem inside_price (le : y < s.p.B u) :
    (s.next d.cu i q a b).M j x y = s.M j x y := by
  unfold next middle
  simp only [fire_internal le]

theorem next_ready : (s.next d.cu i q a b).Ready := by
  refine ⟨d.second.fired,fun x xn => ?_⟩
  change (s.p.insert d.cu).A x < _ ∧
    ↑(Word.full K 0) ≤ (s.next d.cu i q a b).M (2*r) ((s.p.insert d.cu).B x)
      ((s.p.insert d.cu).A x)
  rcases Pack.old_or_fresh d.cu (x:=x) with l|⟨v,cv,rfl⟩
  · rw [s.p.newA d.cu l,s.p.newB d.cu l,d.inside_price (s.p.sep l)]
    obtain ⟨am,bridge⟩ := d.ready.2 x (l.trans d.un)
    exact ⟨am.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),bridge⟩
  · rw [s.p.oldA d.cu v,s.p.oldB d.cu v]
    change old c u v < s.n+(u-c) at xn
    rw [old_ge cv] at xn
    exact d.old_ready (by omega)

theorem old_fact (e : s.R j t x y) :
    (s.next d.cu i q a b).R j (mapKey (old c u) t) (old c u x) (old c u y) := by
  obtain ⟨jr,fit,xy,yn,price⟩ := e
  refine ⟨jr,(fits_map_iff (old_strict c u)).mpr fit,old_strict c u xy,?_,?_⟩
  · change old c u y < s.n+(u-c)
    unfold old
    split <;> omega
  · change ↑((s.p.insert d.cu).code (mapKey (old c u) t)) ≤
      (s.next d.cu i q a b).M _ ((s.p.insert d.cu).A (old c u x))
        ((s.p.insert d.cu).B (old c u y))
    rw [s.p.oldA d.cu x,s.p.oldB d.cu y,s.p.old_code d.cu fit,Pack.band_map]
    exact d.old_price (Nat.lt_succ_of_lt (below_bridge jr _)) (s.p.sep xy).le
      ((s.p.ba _).trans (d.ready.2 _ yn).1) price

theorem inside_fact (e : s.R j t x y) (yu : y < u) :
    (s.next d.cu i q a b).R j t x y := by
  obtain ⟨jr,fit,xy,yn,price⟩ := e
  refine ⟨jr,fit,xy,yn.trans_le (Nat.le_add_right _ _),?_⟩
  change ↑((s.p.insert d.cu).code t) ≤
    (s.next d.cu i q a b).M _ ((s.p.insert d.cu).A x) ((s.p.insert d.cu).B y)
  rw [s.p.newA d.cu (xy.trans yu),s.p.newB d.cu yu,s.p.new_code d.cu fit (xy.trans yu),
    d.inside_price (s.p.strict yu)]
  exact price

theorem endpoint (e : s.R j t x u) (l : Earlier j t i q) :
    (s.next d.cu i q a b).R j t x (old c u c) := by
  obtain ⟨jr,fit,xu,un,price⟩ := e
  have cut := old_cut d.cu
  rw [cut]
  refine ⟨jr,fit,xu,un.trans_le (Nat.le_add_right _ _),?_⟩
  change ↑((s.p.insert d.cu).code t) ≤
    (s.next d.cu i q a b).M _ ((s.p.insert d.cu).A x) ((s.p.insert d.cu).B u)
  have bu : (s.p.insert d.cu).B u = s.p.B u := by
    have f := s.p.oldB d.cu c
    rwa [cut,s.p.move_cut d.cu] at f
  rw [s.p.newA d.cu xu,s.p.new_code d.cu fit xu,bu]
  have lt := below_bridge jr t
  have jr' := Nat.lt_succ_of_lt lt
  have fit' := (s.p.code_fits fit).mono (s.p.pa x).le
  have w := d.first.weaker jr' (s.p.sep xu) fit' d.req.2.2.2.2
    (s.p.earlier fit d.req.2.1 l) price
  rw [old_cut d.first.cu] at w
  have ctrl : ↑b ≤ s.middle c u i q a (2*r) (s.p.B c) (s.p.B u) := d.second.pay.ge
  have v := d.second.weaker jr' (s.p.sep xu) fit' ctrl (.inl lt) w
  rw [old_cut d.second.cu] at v
  exact v

end OmegaY.PTO.Scene.Two
#print axioms OmegaY.PTO.Scene.Two.next_ready
#print axioms OmegaY.PTO.Scene.Two.old_fact
#print axioms OmegaY.PTO.Scene.Two.inside_fact
#print axioms OmegaY.PTO.Scene.Two.endpoint

