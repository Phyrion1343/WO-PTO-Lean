import OneYTruth.Gap.Indexed

/-! Uniform pure program formulas. Variable w names the number set. -/
namespace OmegaY.PTO.Gap.Thin.BareRun
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Nat.Partrec (Code)
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

structure Binary where
  form : ℕ → ℕ → ℕ → Formula
  eval : ∀ {U : Type}, (ℕ → U → U → Prop) → U → U → U → Prop
  small : ∀ w x y, Matrix false (form w x y)
  slots : ∀ w x y i, (form w x y).free false i → i = w ∨ i = x ∨ i = y
  read : ∀ {U : Type} {V : ℕ → U → U → Prop}
      {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} (w x y),
    (form w x y).Real V D σ ζ ↔ eval V (σ w) (σ x) (σ y)

def pairing (w x y z : ℕ) : Formula :=
  let m := w+x+y+z+1
  let n := m+1
  bounded m w (alt
    (.and (bel x y) (.and (NatPlus.mul w y y m) (NatPlus.add w m x z)))
    (.and (.neg (bel x y)) (.and (NatPlus.mul w x x m)
      (bounded n w (.and (NatPlus.add w m x n) (NatPlus.add w n y z))))))

theorem pairing_small (w x y z : ℕ) : Matrix false (pairing w x y z) :=
  .bd _ _ (by omega) (Val.alt_matrix
    (.both (.mem _ _) (.both (NatPlus.mul_matrix _ _ _ _) (NatPlus.add_matrix _ _ _ _)))
    (.both (.neg (.mem _ _)) (.both (NatPlus.mul_matrix _ _ _ _)
      (.bd _ _ (by omega) (.both (NatPlus.add_matrix _ _ _ _) (NatPlus.add_matrix _ _ _ _))))))

theorem pairing_slots (w x y z j : ℕ) (h : (pairing w x y z).free false j) :
    j = w ∨ j = x ∨ j = y ∨ j = z := by
  let m := w+x+y+z+1
  have a := NatPlus.mul_slots w y y m j
  have b := NatPlus.add_slots w m x z j
  have c := NatPlus.mul_slots w x x m j
  have d := NatPlus.add_slots w m x (m+1) j
  have e := NatPlus.add_slots w (m+1) y z j
  simp only [pairing,bounded,alt,bel,free,forall_const] at h
  unfold m at *
  grind only


def Paired (V : ℕ → U → U → Prop) (w x y z : U) : Prop :=
  ∃ m, Mem V m w ∧
    ((Mem V x y ∧ NatPlus.Cert V (NatPlus.Times V w) w y y m ∧
      NatPlus.Cert V (NatPlus.Plus V) w m x z) ∨
     (¬Mem V x y ∧ NatPlus.Cert V (NatPlus.Times V w) w x x m ∧
        ∃ n, Mem V n w ∧ NatPlus.Cert V (NatPlus.Plus V) w m x n ∧
          NatPlus.Cert V (NatPlus.Plus V) w n y z))

theorem pairing_real (w x y z : ℕ) :
    (pairing w x y z).Real V D σ ζ ↔ Paired V (σ w) (σ x) (σ y) (σ z) := by
  simp (disch := omega) only [pairing,Paired,bounded,Real,real_alt,bel,Mem,
    NatPlus.add,NatPlus.mul,NatPlus.cert_real _ _ _ _ _ (NatPlus.plus_reads _ _),
    NatPlus.cert_real _ _ _ _ _ (NatPlus.mul_reads _ _),update_self,update_of_ne]

def zero : Binary where
  form _ _ y := Index.zero y
  eval V _ _ y := Index.Zero V y
  small _ _ _ := Val.empty_matrix _
  slots _ _ _ _ e := Or.inr (.inr (NatPlus.zero_slots _ _ e))
  read _ _ _ := Index.zero_real _

def succ : Binary where
  form _ x y := Check.succOf x y
  eval V _ x y := Check.Succ V x y
  small _ _ _ := Pure.succ_matrix _ _
  slots _ _ _ _ e := Or.inr (Pure.succ_slots _ _ _ e)
  read _ _ _ := Check.succ_real _ _

def left : Binary where
  form w x y := bounded (w+x+y+1) w (pairing w y (w+x+y+1) x)
  eval V w x y := ∃ v, Mem V v w ∧ Paired V w y v x
  small _ _ _ := .bd _ _ (by omega) (pairing_small _ _ _ _)
  slots w x y i h := by
    simp only [bounded,free,bel,forall_const] at h
    have := pairing_slots w y (w+x+y+1) x i
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,pairing_real,update_of_ne,update_self]

def right : Binary where
  form w x y := bounded (w+x+y+1) w (pairing w (w+x+y+1) y x)
  eval V w x y := ∃ v, Mem V v w ∧ Paired V w v y x
  small _ _ _ := .bd _ _ (by omega) (pairing_small _ _ _ _)
  slots w x y i h := by
    simp only [bounded,free,bel,forall_const] at h
    have := pairing_slots w (w+x+y+1) y x i
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,pairing_real,update_of_ne,update_self]

def comp (c d : Binary) : Binary where
  form w x y :=
    let u := w+x+y+1
    bounded u w (.and (d.form w x u) (c.form w u y))
  eval V w x y := ∃ u, Mem V u w ∧ d.eval V w x u ∧ c.eval V w u y
  small _ _ _ := .bd _ _ (by omega) (.both (d.small _ _ _) (c.small _ _ _))
  slots w x y i h := by
    simp only [bounded,free,bel,forall_const] at h
    have := d.slots w x (w+x+y+1) i
    have := c.slots w (w+x+y+1) y i
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,c.read,d.read,update_of_ne,update_self]

def combine (c d : Binary) : Binary where
  form w x y :=
    let u := w+x+y+1
    let v := u+1
    bounded u w (bounded v w (.and (c.form w x u) (.and (d.form w x v) (pairing w u v y))))
  eval V w x y := ∃ u, Mem V u w ∧ ∃ v, Mem V v w ∧
    c.eval V w x u ∧ d.eval V w x v ∧ Paired V w u v y
  small _ _ _ := .bd _ _ (by omega) (.bd _ _ (by omega)
    (.both (c.small _ _ _) (.both (d.small _ _ _) (pairing_small _ _ _ _))))
  slots w x y i h := by
    simp only [bounded,free,bel,forall_const] at h
    have := c.slots w x (w+x+y+1) i
    have := d.slots w x (w+x+y+1+1) i
    have := pairing_slots w (w+x+y+1) (w+x+y+1+1) y i
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,c.read,d.read,pairing_real,update_of_ne,update_self]

def rule (c d : Binary) : Indexed.Rule where
  init := c.form
  tick w x i u v :=
    let s := w+x+i+u+v+1
    let t := s+1
    bounded s w (bounded t w (.and (pairing w i u s)
      (.and (pairing w x s t) (d.form w t v))))
  initM := c.small
  initS := c.slots
  tickM _ _ _ _ _ := .bd _ _ (by omega) (.bd _ _ (by omega)
    (.both (pairing_small _ _ _ _) (.both (pairing_small _ _ _ _) (d.small _ _ _))))
  tickS w x i u v j h := by
    let s := w+x+i+u+v+1
    have := pairing_slots w i u s j
    have := pairing_slots w x s (s+1) j
    have := d.slots w (s+1) v j
    simp only [bounded,free,bel,forall_const] at h
    unfold s at *
    grind only

def ops (c d : Binary) (V : ℕ → U → U → Prop) (w : U) : Indexed.Ops U where
  start := c.eval V w
  next x i u v := ∃ s, Mem V s w ∧ ∃ t, Mem V t w ∧
    Paired V w i u s ∧ Paired V w x s t ∧ d.eval V w t v

theorem rule_reads (c d : Binary) (V : ℕ → U → U → Prop) (w : U) :
    Indexed.Reads (rule c d) V w (ops c d V w) where
  init _ _ _ e := by subst w; exact c.read _ _ _
  tick _ _ _ _ _ e := by
    subst w
    simp (disch := omega) only [rule,ops,bounded,Real,bel,Mem,pairing_real,
      d.read,update_self,update_of_ne]

def recurse (c d : Binary) : Binary where
  form w x y :=
    let a := w+x+y+1
    let i := a+1
    bounded a w (bounded i w (.and (pairing w a i x) (Indexed.cert (rule c d) w a i y)))
  eval V w x y := ∃ a, Mem V a w ∧ ∃ i, Mem V i w ∧ Paired V w a i x ∧
    Indexed.Cert V (ops c d V w) w a i y
  small _ _ _ := .bd _ _ (by omega) (.bd _ _ (by omega)
    (.both (pairing_small _ _ _ _) (Indexed.cert_matrix _ _ _ _ _)))
  slots w x y i h := by
    have := pairing_slots w (w+x+y+1) (w+x+y+1+1) x i
    have := Indexed.cert_slots (rule c d) w (w+x+y+1) (w+x+y+1+1) y i
    simp only [bounded,free,bel,forall_const] at h
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,pairing_real,
      Indexed.cert_real _ _ _ _ _ (rule_reads c d _ _),update_of_ne,update_self]

def call (c : Binary) (w x y z : ℕ) : Formula :=
  let u := w+x+y+z+1
  bounded u w (.and (pairing w x y u) (c.form w u z))

def Call (c : Binary) (V : ℕ → U → U → Prop) (w x y z : U) :=
  ∃ u, Mem V u w ∧ Paired V w x y u ∧ c.eval V w u z

theorem call_small (c : Binary) (w x y z : ℕ) : Matrix false (call c w x y z) :=
  .bd _ _ (by omega) (.both (pairing_small _ _ _ _) (c.small _ _ _))

theorem call_slots (c : Binary) (w x y z i : ℕ) (h : (call c w x y z).free false i) :
    i = w ∨ i = x ∨ i = y ∨ i = z := by
  have := pairing_slots w x y (w+x+y+z+1) i
  have := c.slots w (w+x+y+z+1) z i
  simp only [call,bounded,free,bel,forall_const] at h
  grind only

theorem call_read (c : Binary) (w x y z : ℕ) :
    (call c w x y z).Real V D σ ζ ↔ Call c V (σ w) (σ x) (σ y) (σ z) := by
  simp (disch := omega) only [call,Call,bounded,Real,bel,Mem,pairing_real,
    c.read,update_of_ne,update_self]

set_option maxHeartbeats 800000 in
def search (c : Binary) : Binary where
  form w x y :=
    let a := w+x+y+1
    let m := a+1
    let z := a+2
    let t := a+3
    let v := a+4
    bounded a w (bounded m w (.and (pairing w a m x)
      (.and (.neg (bel y m)) (bounded z w (.and (Index.zero z)
        (.and (call c w a y z) (.neg (bounded t w (.and (.neg (bel t m))
          (.and (bel t y) (.neg (bounded v w
            (.and (call c w a t v) (.neg (.eq v z)))))))))))))))
  eval V w x y := ∃ a, Mem V a w ∧ ∃ m, Mem V m w ∧ Paired V w a m x ∧
    ¬Mem V y m ∧ ∃ z, Mem V z w ∧ Index.Zero V z ∧ Call c V w a y z ∧
      ¬∃ t, Mem V t w ∧ ¬Mem V t m ∧ Mem V t y ∧
        ¬∃ v, Mem V v w ∧ Call c V w a t v ∧ v ≠ z
  small _ _ _ := .bd _ _ (by omega) (.bd _ _ (by omega) (.both (pairing_small _ _ _ _)
    (.both (.neg (.mem _ _)) (.bd _ _ (by omega) (.both (Val.empty_matrix _)
      (.both (call_small _ _ _ _ _) (.neg (.bd _ _ (by omega) (.both (.neg (.mem _ _))
        (.both (.mem _ _) (.neg (.bd _ _ (by omega)
          (.both (call_small _ _ _ _ _) (.neg (.eq _ _)))))))))))))))
  slots w x y i h := by
    let a := w+x+y+1
    have := pairing_slots w a (a+1) x i
    have := NatPlus.zero_slots (a+2) i
    have := call_slots c w a y (a+2) i
    have := call_slots c w a (a+3) (a+4) i
    simp only [bounded,free,bel,forall_const] at h
    unfold a at *
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,pairing_real,call_read,
      Index.zero_real,update_of_ne,update_self,ne_eq]

def program : Code → Binary
  | .zero => zero
  | .succ => succ
  | .left => left
  | .right => right
  | .comp c d => comp (program c) (program d)
  | .pair c d => combine (program c) (program d)
  | .prec c d => recurse (program c) (program d)
  | .rfind' c => search (program c)

end OmegaY.PTO.Gap.Thin.BareRun
